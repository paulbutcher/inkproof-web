/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open Lake DSL

package «inkproof-web-test» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

require «inkproof-web» from ".."
require «inkproof-tools» from git "https://github.com/paulbutcher/inkproof-tools" @ "v0.2.1"

@[default_target]
lean_exe tests where
  root := `Main

lean_lib InkproofWebTest where
  globs := #[.submodules `InkproofWebTest]

lean_exe genchart where
  root := `GenChart

/-- The native and Lasm tests, then the browser tests when Playwright is installed. With
`GUILD_GPU=1` only the browser tests run, in each browser `GUILD_BROWSERS` names. -/
@[test_driver]
script test do
  let gpu := (← IO.getEnv "GUILD_GPU") == some "1"
  unless gpu do
    let driver ← IO.Process.spawn
      { cmd := "lake", args := #["exe", "inkproof-tools/inkproof-test-driver"], cwd := __dir__ }
    let code ← driver.wait
    if code != 0 then return code
  unless ← (__dir__ / "node_modules" / "playwright").pathExists do
    IO.eprintln "::warning::Browser tests skipped: run `npm ci` in test/"
    return 0
  let requested := (← IO.getEnv "GUILD_BROWSERS").getD "chromium"
  let named := if gpu then requested.splitOn " " |>.filter (· != "") else ["chromium"]
  if named.contains "safari" then
    IO.eprintln "::warning::Safari skipped: there is no safaridriver client here yet"
  let browsers := named.filter (· != "safari")
  let mut steps := #[("gpu-js", "bash", #["-c", "d=$(mktemp -d) && ../scripts/gpu-module.sh $d && diff -r $d ../gpu-js"], none),
    ("web", "lake", #["exe", "genchart", "web/public/chart.bin"], none),
    ("build", "npx", #["vite", "build"], none)]
  for b in browsers do
    steps := steps.push (s!"browser {b}", "node", #["--test", "browser.test.mjs"], some b)
  for (name, cmd, args, browser) in steps do
    IO.println s!"== {name}"
    let env := #[("LASM_EDITOR", some "0")] ++ (browser.map fun b => #[("GUILD_BROWSER", some b)]).getD #[]
    let child ← IO.Process.spawn { cmd, args, cwd := __dir__, env }
    let code ← child.wait
    if code != 0 then return code
  return 0
