/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Scale
import Inkproof.Viewport.View

namespace Inkproof.Web

open Inkproof.Scale Inkproof.Viewport

/-- How a chart's data y values map to the coordinates its view is linear in. -/
inductive YScale where
  | linear
  /-- Base 10 logarithm; a value that is not positive has no position. -/
  | log
  /-- `asinh (y / threshold)`: linear within the threshold of zero and logarithmic beyond it. -/
  | symlog (threshold : Float)
  /-- A forward map and its inverse, which the application keeps inverse to each other. -/
  | custom (forward inverse : Float → Float)

namespace YScale

/-- The scale's coordinate of the data value `y`. -/
def forward : YScale → Float → Float
  | .linear, y => y
  | .log, y => Float.log10 y
  | .symlog c, y => Asinh.forward Float.asinh c y
  | .custom f _, y => f y

/-- The data value at the scale's coordinate `u`. -/
def inverse : YScale → Float → Float
  | .linear, u => u
  | .log, u => Float.pow 10 u
  | .symlog c, u => Asinh.backward Float.sinh c u
  | .custom _ g, u => g u

theorem forward_linear (y : Float) : forward .linear y = y := rfl

theorem inverse_linear (u : Float) : inverse .linear u = u := rfl

theorem forward_log (y : Float) : forward .log y = Float.log10 y := rfl

theorem inverse_log (u : Float) : inverse .log u = Float.pow 10 u := rfl

theorem forward_symlog (c y : Float) : forward (.symlog c) y = Float.asinh (y / c) := rfl

theorem inverse_symlog (c u : Float) : inverse (.symlog c) u = c * Float.sinh u := rfl

theorem forward_custom (f g : Float → Float) (y : Float) : forward (.custom f g) y = f y := rfl

theorem inverse_custom (f g : Float → Float) (u : Float) : inverse (.custom f g) u = g u := rfl

/-- The view configuration of data whose y home is given in data values, with that home in the scale's coordinates; the zoom limits and key steps are already in them. -/
def config (s : YScale) (c : ViewConfig Float) : ViewConfig Float :=
  match s with
  | .linear => c
  | _ =>
    let lo := s.forward c.y.home.start
    let hi := s.forward (c.y.home.start + c.y.home.span)
    { c with y := { c.y with home := ⟨lo, hi - lo⟩ } }

theorem config_linear (c : ViewConfig Float) : config .linear c = c := rfl

theorem config_x (s : YScale) (c : ViewConfig Float) : (config s c).x = c.x := by
  cases s <;> rfl

theorem config_y_home (s : YScale) (c : ViewConfig Float) (h : s ≠ .linear) :
    (config s c).y.home = ⟨s.forward c.y.home.start, s.forward (c.y.home.start + c.y.home.span) - s.forward c.y.home.start⟩ := by
  cases s <;> first | exact absurd rfl h | rfl

end YScale

end Inkproof.Web
