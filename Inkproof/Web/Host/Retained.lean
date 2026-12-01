/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Web.Host.SceneCache
import Inkproof.Web.Focus
import Inkproof.Web.Pixels
import Inkproof.Web.Series

namespace Inkproof.Web.Host

open Lasm.JS Inkproof.Gpu

/-- Decode an `inkproof-series` event; none, logged, if its detail is not a series and a flag. -/
def decodeSeriesEvent (event : Value) : IO (Option SeriesEvent) := do
  let detail ← event.get "detail" Value
  let decoded ← try
      pure (SeriesEvent.decode (← detail.get "series" Float) (← detail.get "hidden" Bool))
    catch e =>
      log .warn "inkproof-series event with an unreadable detail" [("error", toString e)]
      pure none
  if decoded.isNone then log .warn "inkproof-series event names no series" []
  return decoded

/-- Like `registerPixels`, for a loader that makes its scene from the canvas's sizes and theme as one `Pixels`. -/
def registerCanvas (tag : String) (build : String → Pixels → IO Scene) (buttons : Bool := false) : IO Unit :=
  registerThemed tag (fun src css backing theme => build src ⟨css, backing, theme⟩) buttons

/-- Like `registerCanvas`, for a chart whose axes carry the titles the element's attributes give. -/
def registerCanvasTitled (tag : String) (build : String → Pixels → AxisTitles → IO Scene) (buttons : Bool := false) : IO Unit :=
  registerTitled tag (fun src css backing theme titles => build src ⟨css, backing, theme⟩ titles) buttons

/-- A chart's buffers on the GPU and the draws recorded for the layers in them, kept across frames. -/
structure Retention where
  cache : SceneCache

/-- A retention numbering its buffers apart from every other chart's. -/
def Retention.new : IO Retention := do pure { cache := ← SceneCache.new }

/-- Forget the buffers, as when the chart's data changed. -/
def Retention.invalidate (r : Retention) : IO Unit := r.cache.invalidate

/-- Build a frame with `f`, given what the chart holds, and keep what `f` leaves. -/
def Retention.build {α : Type} (r : Retention) (f : Retained → Bool → IO (Retained × α)) : IO α :=
  r.cache.buildRetained f

/-- Asks a chart to be made again from its page's current data: the element's `src` names it. -/
abbrev Redraw := Value → IO Unit

/-- Like `registerFocusedAs`, and returns a `Redraw`: it forgets the chart's buffers, calls `build` again with the canvas's last size, and sets the scene, keeping the legend's hidden series and the focus alphas. A chart not yet drawn is left alone. -/
def registerFocusedRedrawable (tag : String) (build : String → Pixels → Retention → IO (Array Bool → Array Float → IO Scene)) : IO Redraw := do
  let hidden ← IO.mkRef (({} : Std.HashMap String Hidden))
  let alphas ← IO.mkRef (({} : Std.HashMap String (Array Float)))
  let draws ← IO.mkRef (({} : Std.HashMap String ((Array Bool → Array Float → IO Scene) × Nat)))
  let caches ← IO.mkRef (({} : Std.HashMap String Retention))
  let sizes ← IO.mkRef (({} : Std.HashMap String Pixels))
  let make (src : String) (px : Pixels) : IO Scene := do
    let cache ← match (← caches.get).get? src with
      | some c => pure c
      | none => do let c ← Retention.new; caches.modify (·.insert src c); pure c
    let draw ← build src px cache
    let scene ← draw ((← hidden.get).getD src #[]) ((← alphas.get).getD src #[])
    draws.modify (·.insert src (draw, scene.access.traces.size))
    return scene
  registerCanvas tag fun src px => do
    sizes.modify (·.insert src px)
    make src px
  let source (event : Value) : IO String := do
    (← event.get "target" Value).callMethod "getAttribute" #[toJS "src"] String
  let toggled ← Function.ofSyncFn fun args => do
    if let some (Data.ref event _) := args[0]? then
      if let some e ← decodeSeriesEvent event then
        let src ← source event
        if let some (draw, count) := (← draws.get).get? src then
          let off := Hidden.apply count ((← hidden.get).getD src #[]) e
          hidden.modify (·.insert src off)
          setScene (← event.get "target" Value) (← draw off ((← alphas.get).getD src #[]))
    return .undefined
  let focused ← Function.ofSyncFn fun args => do
    if let some (Data.ref event _) := args[0]? then
      let src ← source event
      if let some (draw, count) := (← draws.get).get? src then
        let detail ← event.get "detail" Value
        let series ← match ← detail.get "series" Data with
          | .number n => pure (SeriesEvent.decode n false |>.map (·.series))
          | _ => pure none
        let next := Focus.alphas count (← detail.get "alpha" Float) series
        alphas.modify (·.insert src next)
        setScene (← event.get "target" Value) (← draw ((← hidden.get).getD src #[]) next)
    return .undefined
  let doc ← (← global).get "document"
  doc.callMethod "addEventListener" #[toJS "inkproof-series", toJS toggled] Unit
  doc.callMethod "addEventListener" #[toJS "inkproof-focus", toJS focused] Unit
  return fun element => do
    let src ← element.callMethod "getAttribute" #[toJS "src"] String
    if let some px := (← sizes.get).get? src then
      if let some c := (← caches.get).get? src then c.invalidate
      setScene element (← make src px)

/-- Define the element `tag`, and draw each chart `build` makes of its `src` for its canvas's size, the series its legend has hidden and the opacity of each series, which its `focus` attribute lowers for those away from the pointer; a series past the end of the array is opaque. A click on a legend entry or a change of focus draws again by calling what `build` returned, and only a change of size calls `build` again. `build` is given the chart's `Retention`, kept for the page's life per `src`. -/
def registerFocusedAs (tag : String) (build : String → Pixels → Retention → IO (Array Bool → Array Float → IO Scene)) : IO Unit := do
  let _ ← registerFocusedRedrawable tag build

/-- Like `registerFocusedAs`, for a chart that does not dim series. -/
def registerRetainedAs (tag : String) (build : String → Pixels → Retention → IO (Array Bool → IO Scene)) : IO Unit :=
  registerFocusedAs tag fun src px r => do
    let draw ← build src px r
    return fun off _ => draw off

/-- Like `registerRetainedAs`, and returns a `Redraw` for when the page's data changes. -/
def registerRetainedRedrawable (tag : String) (build : String → Pixels → Retention → IO (Array Bool → IO Scene)) : IO Redraw :=
  registerFocusedRedrawable tag fun src px r => do
    let draw ← build src px r
    return fun off _ => draw off

end Inkproof.Web.Host
