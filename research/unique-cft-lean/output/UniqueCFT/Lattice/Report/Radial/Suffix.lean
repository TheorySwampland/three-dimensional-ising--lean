module

public import UniqueCFT.Lattice.Report.Radial.Map
public import UniqueCFT.Lattice.Report.Speed.Measured

/-! A suffix of an actual block orbit is an orbit in its own right,
at exactly the new initial width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t n : ℕ}

namespace Allowed

def reindex (W : Allowed P s) (h : s = t) : Allowed P t := h ▸ W

theorem reindex_slot (W : Allowed P s) (h : s = t) : (W.reindex h).slot = W.slot := by
  subst t
  rfl

theorem reindex_radial (W : Allowed P s) (h : s = t) (w : Weight) (a : P.menu.A) :
    (W.reindex h).radial w a = W.radial w a := by
  subst t
  rfl

theorem reindex_gain (W : Allowed P s) (h : s = t) (g : Gain P) :
    g _ (W.reindex h) = g _ W := by
  subst t
  rfl

theorem reindex_follows {W : Allowed P s} {Y : Allowed P (s*n)}
    {hn : 0 < n} {b : ℝ} (h : s = t) (h' : s*n = t*n) (hf : W.Follows Y hn b) :
    (W.reindex h).Follows (Y.reindex h') hn b := by
  subst t
  exact hf

end Allowed

namespace Orbit

variable (O : Orbit P s n) (j : ℕ)

theorem suffix_width (s n j k : ℕ) : scale s n (j+k) = scale (scale s n j) n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change scale s n (j+k) * n = scale (scale s n j) n k * n
    rw [ih]

def suffix : Orbit P (scale s n j) n where
  ratio := O.ratio
  state k := (O.state (j+k)).reindex (suffix_width s n j k)
  gain k := O.gain (j+k)
  follows k := Allowed.reindex_follows (suffix_width s n j k) (suffix_width s n j (k+1))
    (O.follows (j+k))

theorem suffix_slot (k : ℕ) :
    ((O.suffix j).state k).slot = (O.state (j+k)).slot :=
  Allowed.reindex_slot _ _

theorem suffix_radial (w : Weight) (a : P.menu.A) (k : ℕ) :
    ((O.suffix j).state k).radial w a = (O.state (j+k)).radial w a :=
  Allowed.reindex_radial _ _ _ _

theorem suffix_policy (g : Gain P) (h : ∀ k, O.gain k = g _ (O.state k)) (k : ℕ) :
    (O.suffix j).gain k = g _ ((O.suffix j).state k) :=
  (h (j+k)).trans (Allowed.reindex_gain _ _ g).symm

theorem suffix_measured (h : O.Measured) : (O.suffix j).Measured :=
  O.suffix_policy j (fun _ W => W.secondGain n) h

end Orbit
end UniqueCFT.Report
end
