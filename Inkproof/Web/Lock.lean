/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace Inkproof.Web

/-- Whether a click on the plot holds the cursor where it is until the next click: not at all, on every chart of the group, or on the chart clicked alone. -/
inductive Lock where
  | off
  | shared
  | kept
  deriving BEq

namespace Lock

/-- Validate the raw `lock` attribute: a missing one means no lock, `shared` locks the whole group and `local` only the chart clicked. -/
def parse : Option String → Except String Lock
  | none => pure .off
  | some "shared" => pure .shared
  | some "local" => pure .kept
  | some w => throw s!"attribute lock has {w}, expected shared or local"

theorem parse_none : parse none = .ok .off := rfl

theorem parse_shared : parse (some "shared") = .ok .shared := rfl

theorem parse_local : parse (some "local") = .ok .kept := rfl

end Lock

end Inkproof.Web
