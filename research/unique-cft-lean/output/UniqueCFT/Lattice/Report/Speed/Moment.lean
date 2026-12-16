module

public import UniqueCFT.Lattice.Report.Speed.Measured
import Mathlib.Tactic.Linarith

/-! Joint continuity of the measured calibration and its true successor,
uniform over all admissible fine widths and tables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Protocol.Measured

open Filter QFTModel.Ising3D
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t n : ℕ} {W : Allowed P s} {U : Allowed P t}
    {Y : Allowed P (s*n)} {Z : Allowed P (t*n)} {hn : 0 < n}
    {a : P.menu.A} {ε : ℝ} (C : P.Measured n)

include C in
theorem gain_uniform (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {s t : ℕ} {W : Allowed P s} {U : Allowed P t} {a : P.menu.A},
      (∀ x, dist (W.q a x) (U.q a x) ≤ δ) →
      dist (W.secondGain n) (U.secondGain n) < ε := by
  let B := C.high * n
  have hb : 0 < B := mul_pos C.upper (Nat.cast_pos.mpr C.ready.width)
  let η := min (1/2) (ε/B/4)
  have hp : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨d,_,h⟩ := exists_shield ν hp
  let A := ((Report.buffer d n).card:ℝ)
  have ha : 0 ≤ A := Nat.cast_nonneg _
  let δ := η / (A+1)
  have hd : 0 < δ := div_pos hp (by positivity)
  have he : (A+1) * δ = η := mul_div_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  intro s t W U a hu
  apply (C.gain_dist h (min_le_left _ _) hu).trans_lt
  change B * (2*η + A*δ) < ε
  rw [← lt_div_iff₀' hb]
  have hh : η ≤ ε/B/4 := min_le_right _ _
  linarith only [he,hd,hp,hh]

include C in
theorem update_uniform (i : P.menu.I) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {s t : ℕ} {W : Allowed P s} {U : Allowed P t}
      {Y : Allowed P (s*n)} {Z : Allowed P (t*n)} {hn : 0 < n} {a : P.menu.A},
      W.Follows Y hn (W.secondGain n) → U.Follows Z hn (U.secondGain n) →
      Y.slot = i → Z.slot = i → (∀ x, dist (W.q a x) (U.q a x) ≤ δ) →
      ∀ c x, dist (Y.q c x) (Z.q c x) < ε := by
  obtain ⟨δ,hδ,h⟩ := Allowed.Follows.moving_uniform n i hε
  obtain ⟨η,hη,hg⟩ := C.gain_uniform hδ
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro s t W U Y Z hn a hy hz hY hZ hc
  exact h (a := a) hy hz hY hZ (fun x => (hc x).trans (min_le_left _ _))
    (hg (a := a) (fun x => (hc x).trans (min_le_right _ _))).le

include C in
theorem update_eq (hy : W.Follows Y hn (W.secondGain n))
    (hz : U.Follows Z hn (U.secondGain n)) (hi : Y.slot = Z.slot)
    (h : W.q a = U.q a) (c : P.menu.A) : Y.q c = Z.q c := by
  funext x
  by_contra hne
  obtain ⟨δ,hδ,hc⟩ := C.update_uniform Z.slot (dist_pos.mpr hne)
  exact (lt_irrefl _) (hc (a := a) hy hz hi rfl (fun _ => by rw [h,dist_self]; exact hδ.le) c x)

end UniqueCFT.Report.Protocol.Measured
end
