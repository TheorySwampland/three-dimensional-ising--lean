module

public import UniqueCFT.Analysis.Rigidity.Ward.Calibration
public import UniqueCFT.Analysis.Rigidity.Profile.TailSum
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Positivity

/-! Any local replacement decaying faster than the inverse volume
contributes just one constant. Only the difference has to be summable,
and the value at the zero lattice point is retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Real Quadrature
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Profile.Vector → ℝ} {R K c r τ : ℝ} {g : Profile.Vector → E} {f : Index → E}

def weighted (χ : Profile.Vector → ℝ) (f : Index → E) (r : ℝ) (z : Index) :=
  χ (r⁻¹ • castIndex z) • f z

def principal (g : Profile.Vector → E) (z : Index) :=
  if z = 0 then 0 else g (castIndex z)

theorem weighted_summable (hχ : Profile.Cutoff χ R) (f : Index → E) (hr : 0 < r) :
    Summable (weighted χ f r) := by
  refine summable_of_ne_finset_zero (s := active 1 (R*r)) fun z hz => ?_
  have ht := outside_active (H := 1) (x := 0) (A := R*r) (f := fun x => χ (r⁻¹ • x))
    (by decide) (fun _ hx => hχ.far hr hx) (by simp) hz
  simp only [offset,Nat.cast_one,inv_one,one_smul,add_zero] at ht
  rw [weighted,ht,zero_smul]

theorem principal_sum (χ : Profile.Vector → ℝ) (g : Profile.Vector → E) (r : ℝ) :
    (∑' z, weighted χ (principal g) r z) = lattice χ g r := by
  refine tsum_congr fun z => ?_
  by_cases hz : z = 0 <;> simp [weighted,principal,hz]

theorem weighted_sub (hχ : Profile.Cutoff χ R) (f : Index → E) (g : Profile.Vector → E)
    (hr : 0 < r) :
    (∑' z, weighted χ f r z) - lattice χ g r = ∑' z, weighted χ (f-principal g) r z := by
  rw [← principal_sum,← (weighted_summable hχ f hr).tsum_sub
    (weighted_summable hχ (principal g) hr)]
  exact tsum_congr fun _ => (smul_sub _ _ _).symm

theorem weighted_tail (hχ : Profile.Cutoff χ R) (hc : 0 < c) (hK : 0 ≤ K)
    (hf : ∀ z, 1 < ‖castIndex z‖ → ‖f z‖ ≤ K / ‖castIndex z‖^(3+c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r →
      Summable (fun z => ‖weighted χ f r z - f z‖) ∧
      ∑' z, ‖weighted χ f r z - f z‖ ≤ M / r^c := by
  obtain ⟨D,hD,hd⟩ := Profile.tail_sum ℝ hc
  obtain ⟨B,hB⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
  have hB' := (norm_nonneg _).trans (hB 0)
  refine ⟨D*((B+1)*K),by positivity,fun r hr => ?_⟩
  have hp := zero_lt_one.trans_le hr
  have ht := hd ((B+1)*K) r (fun z => ‖weighted χ f r z - f z‖) (by positivity) hr
  have hz (z : Index) (ha : ‖Profile.realPoint z‖ ≤ r) : ‖weighted χ f r z - f z‖ = 0 := by
    rw [weighted,hχ.near hp (show ‖castIndex z‖ ≤ r from ha),one_smul,sub_self,norm_zero]
  have hu (z : Index) (ha : r < ‖Profile.realPoint z‖) :
      ‖‖weighted χ f r z - f z‖‖ ≤ (B+1)*K / ‖Profile.realPoint z‖^(3+c) := by
    rw [Real.norm_of_nonneg (norm_nonneg _),weighted,mul_div_assoc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,add_mul,one_mul]
    have hb := hf z (hr.trans_lt ha)
    exact add_le_add (mul_le_mul (hB _) hb (norm_nonneg _) hB') hb
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using ht hz hu

variable [CompleteSpace E]

theorem weighted_error (hχ : Profile.Cutoff χ R) (hc : 0 < c) (hK : 0 ≤ K)
    (hf : ∀ z, 1 < ‖castIndex z‖ → ‖f z‖ ≤ K / ‖castIndex z‖^(3+c)) :
    Summable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r →
      ‖(∑' z, weighted χ f r z) - ∑' z, f z‖ ≤ M / r^c := by
  obtain ⟨M,hM,ht⟩ := weighted_tail hχ hc hK hf
  have hs : Summable f := by
    have he := (weighted_summable hχ f zero_lt_one).sub (ht 1 le_rfl).1.of_norm
    simpa only [sub_sub_cancel] using he
  refine ⟨hs,M,hM,fun r hr => ?_⟩
  rw [← (weighted_summable hχ f (zero_lt_one.trans_le hr)).tsum_sub hs]
  exact (norm_tsum_le_tsum_norm (ht r hr).1).trans (ht r hr).2

theorem replacement (hχ : Profile.Cutoff χ R) (hc : 0 < c) (hK : 0 ≤ K)
    (hf : ∀ z, 1 < ‖castIndex z‖ → ‖f z - g (castIndex z)‖ ≤ K / ‖castIndex z‖^(3+c)) :
    Summable (f-principal g) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r →
      ‖(∑' z, weighted χ f r z) - lattice χ g r - ∑' z, (f-principal g) z‖ ≤ M / r^c := by
  have hh (z : Index) (hz : 1 < ‖castIndex z‖) :
      ‖(f-principal g) z‖ ≤ K / ‖castIndex z‖^(3+c) := by
    have hn : z ≠ 0 := by rintro rfl; norm_num at hz
    rw [Pi.sub_apply,principal,ite_eq_right hn]
    exact hf z hz
  obtain ⟨hs,M,hM,ht⟩ := weighted_error hχ hc hK hh
  refine ⟨hs,M,hM,fun r hr => ?_⟩
  rw [weighted_sub hχ f g (zero_lt_one.trans_le hr)]
  exact ht r hr

end UniqueCFT.Rigidity.Ward
end
