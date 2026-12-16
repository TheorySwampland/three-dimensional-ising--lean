module

public import UniqueCFT.Entropy.Isolated.Open
public import UniqueCFT.Entropy.Pulse.Increment
import Mathlib.Tactic.Linarith

/-! Continuity of finite mutual information on shrinking exteriors.
The matrix approximation error on the fixed inner probe is controlled
uniformly by its error on the very first exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra Filter Set
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {X Y F P Q : VonNeumannAlgebra H} {S : ℕ → VonNeumannAlgebra H}

/-- Enlarging the second algebra increases the deficit due to replacing
the first algebra by one of its internal matrix factors. -/
theorem info_deficit (v : Vacuum Ω) (ha : Approximable Y) (hf : Factor F) (hi : F ≤ Y)
    (hp : P ≤ Q) (hd : Apart Q Y) (he : FiniteInfo Ω Y Q) :
    mutualInfo Ω Y P - mutualInfo Ω F P ≤ mutualInfo Ω Y Q - mutualInfo Ω F Q := by
  have ht := change_le hf hi Ω P Q
  rw [change,he.charge_inclusion v.unit v.recovery ha hp hd] at ht
  have h := (ENNReal.ofReal_le_ofReal_iff
    (sub_nonneg.mpr (he.mutual_mono v.unit hp))).mp ht
  linarith only [h]

theorem exterior_info_tendsto (v : Vacuum Ω) (ha : Approximable Y)
    (hm : Monotone S) (hS : ∀ n, S n ≤ X) (hg : ∀ B, (∀ n, S n ≤ B) → X ≤ B)
    (hi : Y ≤ S 0) (hf : FiniteInfo Ω Y (S 0).commutant) :
    Tendsto (fun n => mutualInfo Ω Y (S n).commutant) atTop
      (𝓝 (mutualInfo Ω Y X.commutant)) := by
  have hd : Apart (S 0).commutant Y := anti hi
  obtain ⟨F,hF⟩ := ha
  have ht := hf.tendsto_inner_left v.unit hd.symm (hF.inner Ω)
  have hx := (hf.mono v.unit le_rfl (anti (hS 0))).tendsto_inner_left
    v.unit (hd.mono (anti (hS 0)) le_rfl).symm (hF.inner Ω)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le
      ((hf.mono v.unit le_rfl (anti (hm (Nat.zero_le n)))).mutual_mono v.unit (anti (hS n)))
  · intro b hb
    have hl := hx.add (ht.const_sub (mutualInfo Ω Y (S 0).commutant))
    rw [sub_self,add_zero] at hl
    obtain ⟨i,hi'⟩ := (hl.eventually_lt_const hb).exists
    have hu := exterior_tendsto v.unit (hF.factor i) hm hS hg ((hF.subset i).trans hi)
    filter_upwards [(hu.add_const
      (mutualInfo Ω Y (S 0).commutant - mutualInfo Ω (F i) (S 0).commutant)).eventually_lt_const hi']
      with n hn
    have he := info_deficit v ⟨F,hF⟩ (hF.factor i) (hF.subset i) (anti (hm (Nat.zero_le n))) hd hf
    linarith only [he,hn]

variable {M : Set ℂ → VonNeumannAlgebra H} {A : ℕ → Set ℂ} {U W : Set ℂ}

theorem OpenLimit.exterior_info (hg : OpenLimit M) (hm : Monotone M)
    (v : Vacuum Ω) (ha : Approximable (M W))
    (hA : Monotone A) (ho : ∀ n, IsOpen (A n)) (he : ⋃ n, A n = U)
    (hi : W ⊆ A 0) (hf : FiniteInfo Ω (M W) (M (A 0)).commutant) :
    Tendsto (fun n => mutualInfo Ω (M W) (M (A n)).commutant) atTop
      (𝓝 (mutualInfo Ω (M W) (M U).commutant)) := by
  subst U
  exact exterior_info_tendsto v ha (hm.comp hA) (fun n => hm (subset_iUnion _ n))
    (hg A hA ho) (hm hi) hf

theorem OpenLimit.exterior_info_eventually (hg : OpenLimit M) (hm : Monotone M)
    (v : Vacuum Ω) (ha : Approximable (M W))
    (hA : Monotone A) (ho : ∀ n, IsOpen (A n)) (he : ⋃ n, A n = U)
    (hi : ∃ j, W ⊆ A j ∧ FiniteInfo Ω (M W) (M (A j)).commutant) :
    Tendsto (fun n => mutualInfo Ω (M W) (M (A n)).commutant) atTop
      (𝓝 (mutualInfo Ω (M W) (M U).commutant)) := by
  obtain ⟨j,hj,hf⟩ := hi
  have ht : Monotone (fun n => A (n+j)) := fun _ _ h => hA (Nat.add_le_add_right h _)
  have hu : ⋃ n, A (n+j) = U := by
    rw [← he]
    exact Subset.antisymm (iUnion_subset fun n => subset_iUnion _ (n+j))
      (iUnion_mono fun n => hA (Nat.le_add_right _ _))
  exact (tendsto_add_atTop_iff_nat j).mp (hg.exterior_info hm v ha ht (fun _ => ho _) hu
    (by simpa using hj) (by simpa using hf))

end UniqueCFT.Entropy.Isolated
end
