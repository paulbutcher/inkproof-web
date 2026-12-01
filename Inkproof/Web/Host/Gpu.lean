/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lasm.JS

namespace Inkproof.Web.Host
open Lasm.JS

/-- A fresh interpreter state (its buffer, program and uniform tables). -/
@[js "inkproof-gpu-js" "newState"] opaque newState : IO Value

/-- Delete every GL object the state holds and empty it. -/
@[js "inkproof-gpu-js" "releaseState"] opaque releaseState : Value → Value → IO Unit

/-- Interpret an encoded command list on a WebGL2 context. -/
@[js "inkproof-gpu-js" "run"] opaque run : Value → Value → ByteArray → IO Unit

/-- Like `run`, for a `Uint8Array` already in JavaScript. -/
@[js "inkproof-gpu-js" "run"] opaque runBuffer : Value → Value → Value → IO Unit

/-- Interpret `head` followed by each of `segments`, which are copied one after another into a `Uint8Array` outside the WebAssembly heap, so the frame is never joined there. -/
def runSegments (gl state : Value) (head : ByteArray) (segments : Array ByteArray) : IO Unit := do
  let total := segments.foldl (· + ·.size) head.size
  let ctor ← (← global).get "Uint8Array"
  let bytes ← ctor.new #[toJS total]
  bytes.callMethod "set" #[toJS head, toJS 0] Unit
  let mut offset := head.size
  for segment in segments do
    bytes.callMethod "set" #[toJS segment, toJS offset] Unit
    offset := offset + segment.size
  runBuffer gl state bytes

end Inkproof.Web.Host
