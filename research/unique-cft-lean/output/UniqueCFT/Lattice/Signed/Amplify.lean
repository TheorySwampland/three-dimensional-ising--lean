module

public import UniqueCFT.Lattice.Signed.Normalize
public import UniqueCFT.Lattice.Signed.ScaleChoice
public import UniqueCFT.Lattice.Signed.Power
import Mathlib.Tactic.Ring

/-! Pull a bound on the two fixed shells back to arbitrary endpoint
readings. Each pair of endpoints uses the square of its prediction
cost, and translations preserve the whole inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory IsingI.BoxHit
open UniqueCFT.Transfer (shell mem_shell separates_shell)
open Entropy.Transfer (Separates)
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid

variable {ν : CriticalState} {A B W T : Finset Site} {K X Y : ℝ}
    {r R n m : ℕ}

theorem UnitShellBound.pull (h : UnitShellBound ν n m K)
    (hW : W ⊆ box n) (hT : T ⊆ box (3*m) \ box (2*m))
    (hi : Separates ν.val A W B) (ho : Separates ν.val W T B)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hi' : ∀ F : SpinConfiguration → ℝ, SpinLocal A F →
      PredictableAt ν A W F (X * ∫ σ, |F σ| ∂ν.val.toMeasure))
    (ho' : ∀ H : SpinConfiguration → ℝ, SpinLocal B H →
      PredictableAt ν B T H (Y * ∫ σ, |H σ| ∂ν.val.toMeasure))
    (F G H J : SpinConfiguration → ℝ)
    (hf : SpinLocal A F) (hg : SpinLocal A G) (hh : SpinLocal B H) (hj : SpinLocal B J) :
    |spinDet ν F G H J| ≤ X^2 * Y^2 * K *
      (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |G σ| ∂ν.val.toMeasure) *
      (∫ σ, |H σ| ∂ν.val.toMeasure) * (∫ σ, |J σ| ∂ν.val.toMeasure) := by
  let l (f : SpinConfiguration → ℝ) := ∫ σ, |f σ| ∂ν.val.toMeasure
  let u f := scaledRecord ν A W f (X * l f)
  let v f := scaledRecord ν B T f (Y * l f)
  have hu f : SpinLocal (box n) (u f) := (scaledRecord_local _ _ _ _ _).mono hW
  have hv f : SpinLocal (box (3*m) \ box (2*m)) (v f) := (scaledRecord_local _ _ _ _ _).mono hT
  have hb := h (u F) (u G) (v H) (v J) (hu F) (hu G) (hv H) (hv J)
    (hi' F hf).unit (hi' G hg).unit (ho' H hh).unit (ho' J hj).unit
  have hn f : 0 ≤ l f := integral_nonneg fun _ => abs_nonneg _
  have he : spinDet ν F G H J = (X*l F * (X*l G) * (Y*l H) * (Y*l J)) *
      spinDet ν (u F) (u G) (v H) (v J) := by
    change spinCov ν F H * spinCov ν G J - spinCov ν F J * spinCov ν G H =
      (X*l F * (X*l G) * (Y*l H) * (Y*l J)) *
        (spinCov ν (u F) (v H) * spinCov ν (u G) (v J) -
          spinCov ν (u F) (v J) * spinCov ν (u G) (v H))
    rw [spinCov_scaled hi ho hf hh (hi' F hf) (ho' H hh),
      spinCov_scaled hi ho hg hj (hi' G hg) (ho' J hj),
      spinCov_scaled hi ho hf hj (hi' F hf) (ho' J hj),
      spinCov_scaled hi ho hg hh (hi' G hg) (ho' H hh)]
    unfold u v l
    ring
  have hc : 0 ≤ X*l F * (X*l G) * (Y*l H) * (Y*l J) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx (hn F)) (mul_nonneg hx (hn G)))
      (mul_nonneg hy (hn H))) (mul_nonneg hy (hn J))
  rw [he, abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (by unfold l; ring)

theorem SignedDeterminantAt.shift (h : SignedDeterminantAt ν 0 r R K) (o : Site) :
    SignedDeterminantAt ν o r R K := by
  intro U V hu hv F G H J hf hg hh hj
  have hi (x : Site) (hx : x ∈ translate (-o) U) : latticeRadius (x - 0) ≤ r := by
    simpa only [sub_neg_eq_add, add_sub_cancel_right, sub_zero] using hu _ (mem_translate.mp hx)
  have ho (x : Site) (hx : x ∈ translate (-o) V) : R ≤ latticeRadius (x - 0) := by
    simpa only [sub_neg_eq_add, add_sub_cancel_right, sub_zero] using hv _ (mem_translate.mp hx)
  have hs := h _ _ hi ho _ _ _ _ (hf.shift (-o)) (hg.shift (-o)) (hh.shift (-o)) (hj.shift (-o))
  rw [spinCov_shift ν _ hf hh, spinCov_shift ν _ hg hj, spinCov_shift ν _ hf hj,
    spinCov_shift ν _ hg hh] at hs
  have hl {S : Finset Site} {f : SpinConfiguration → ℝ} (hs : SpinLocal S f) :
      (∫ σ, |shiftReading (-o) f σ| ∂ν.val.toMeasure) = ∫ σ, |f σ| ∂ν.val.toMeasure :=
    hs.abs.integral_translate ν (-o)
  rwa [hl hf, hl hg, hl hh, hl hj] at hs

private theorem shell_subset (n : ℕ) : shell 0 n ⊆ box n := by
  intro i hi
  apply mem_box_iff_latticeRadius_le.mpr
  simpa only [sub_zero] using (mem_shell.mp hi).le

private theorem shell_subset_ring {m : ℕ} (hm : 0 < m) :
    shell 0 (3*m) ⊆ box (3*m) \ box (2*m) := by
  intro i hi
  refine Finset.mem_sdiff.mpr ⟨shell_subset _ hi, ?_⟩
  intro he
  have hl := mem_box_iff_latticeRadius_le.mp he
  have hh : latticeRadius i = 3 * m := by simpa only [sub_zero] using mem_shell.mp hi
  omega

/-- Two centered shell projections capture the cost even when the
initial radius stays bounded while the terminal one tends to infinity. -/
theorem BoundedShell.small (h : BoundedShell ν) : SignedDeterminantSmall ν := by
  obtain ⟨b, C, hb, hc, hp⟩ := exists_prediction_centered ν
  intro ε he
  obtain ⟨d, hd, hs⟩ := h.uniform hb (show 0 < ε / (27 * C^4) by positivity)
  have hb' : 0 < b := by omega
  have hd' : 0 < d := hb'.trans_le hd
  refine ⟨b * (3 * (d*d)), hb.trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
  intro o r R hr hR
  let n := d*r
  let m := d*n
  have hn : 0 < n := Nat.mul_pos hd' hr
  have hm : 0 < m := Nat.mul_pos hd' hn
  have hrn : r < n := lt_mul_of_one_lt_left hr (show 1 < d by omega)
  have hnm : n < 3*m := by
    have : n ≤ m := Nat.le_mul_of_pos_left _ hd'
    omega
  have hmr : b * (3*m) ≤ R := by simpa only [m, n, mul_assoc] using hR
  have hmr' : 3*m ≤ R := (Nat.le_mul_of_pos_left _ hb').trans hmr
  have hR' : 0 < R := by omega
  change SignedDeterminantAt ν o r R (ε * (density ν R / density ν r))
  refine (SignedDeterminantAt.shift ?_ o).mono (shell_scale_cost ν hr hn hm hR' hc he)
  intro A B ha hb' F G H J hf hg hh hj
  let W := shell 0 n
  let T := shell 0 (3*m)
  have hw (x : Site) (hx : x ∈ W) : latticeRadius (x-0) = n := mem_shell.mp hx
  have ht (x : Site) (hx : x ∈ T) : latticeRadius (x-0) = 3*m := mem_shell.mp hx
  have hi : Entropy.Transfer.Separates ν.val A W B :=
    separates_shell ν (fun x hx => (ha x hx).trans_lt hrn)
      (fun y hy => hnm.le.trans (hmr'.trans (hb' y hy)))
  have ho : Entropy.Transfer.Separates ν.val W T B :=
    separates_shell ν (fun x hx => (hw x hx).trans_lt hnm)
      (fun y hy => hmr'.trans (hb' y hy))
  have hi' := (hp 0 r n hr (Nat.mul_le_mul_right r hd) A W ha
    (fun x hx => (hw x hx).ge)).1
  have ho' := (hp 0 (3*m) R (by omega) hmr T B (fun x hx => (ht x hx).le) hb').2
  exact (hs r hr).pull (X := C * Real.sqrt (density ν n / density ν r))
    (Y := C * Real.sqrt (density ν R / density ν (3*m))) (shell_subset n) (shell_subset_ring hm) hi ho
    (mul_nonneg hc.le (Real.sqrt_nonneg _)) (mul_nonneg hc.le (Real.sqrt_nonneg _))
    hi' ho' F G H J hf hg hh hj

theorem BoundedShell.power (h : BoundedShell ν) : SignedDeterminant ν :=
  h.small.power

end UniqueCFT.Mixing
end
