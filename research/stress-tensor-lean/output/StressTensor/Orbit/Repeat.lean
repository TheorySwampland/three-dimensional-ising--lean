module

public import StressTensor.Orbit.Drift
import Mathlib.MeasureTheory.Integral.Pi
import UniqueCFT.Lattice.Even.WickLimit

/-! In powers of a displaced reading the same pair of shifts is used
at every center. Thus only copies of the same slot may approach one
another when the two entire reflected supports are separated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D StressTensor.Separation

variable {a R B δ : ℝ} {f : Point 2 → ℝ}

def copies (k : ℕ) (g h : Fin 4) (u : Shift) : Plan k (k*2) where
  leg := finProdFinEquiv.symm.toEmbedding
  mirror j := ![g,h] (finProdFinEquiv.symm j : PairLabel k).2
  shift j := u (finProdFinEquiv.symm j : PairLabel k).2

def copiesGrid (P : Grid a) (k : ℕ) (g h : Fin 4) (i : Fin (k*2)) : Grid a :=
  reflectedGrid P (![g,h] (finProdFinEquiv.symm i : PairLabel k).2)

def copiesWeight (k : ℕ) (f : Point 2 → ℝ) (x : Config 2 k) := ∏ i, f (x i)

theorem copiesWeight_measurable (k : ℕ) (hf : Measurable f) :
    Measurable (copiesWeight k f) :=
  Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))

theorem copiesWeight_bound (k : ℕ) (hb : ∀ x, |f x| ≤ B) (x : Config 2 k) :
    |copiesWeight k f x| ≤ B^k := by
  rw [copiesWeight,Finset.abs_prod,← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb (x i))

theorem placed_power (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (k : ℕ) (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ) (u : Shift) (σ : SpinConfiguration) :
    placed ν p P g h R f u σ ^ k =
      sample ν p a (configurationVolume R k) (copiesWeight k f)
        ((copies k g h u).sampleSites (copiesGrid P k g h)) σ := by
  unfold placed sample
  rw [← Fin.prod_const,← integral_fintype_prod_eq_prod
    (μ := fun _ : Fin k => localVolume R)
    (fun _ x => f x * spinProduct ν p a (pairSites P g h u x) σ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.prod_mul_distrib]
  refine congrArg (copiesWeight k f x * ·) ?_
  let e : PairLabel k ≃ Fin (k * 2) := finProdFinEquiv
  let b := fun j => spinValue σ ((copies k g h u).sampleSites (copiesGrid P k g h) x j) /
    normalization ν p a
  change _ = ∏ j, b j
  rw [← Fintype.prod_equiv e (fun i => b (e i)) b (fun _ => rfl),Fintype.prod_prod_type]
  simp only [b, e, Plan.sampleSites, copiesGrid, copies, Plan.loc, Plan.vertex,
    Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  rfl

theorem integral_placed_power (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (k : ℕ) (g h : Fin 4) (R : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (u : Shift) :
    (∫ σ, placed ν p P g h R f u σ ^ k ∂ν.val.toMeasure) =
      ∫ x, copiesWeight k f x * spinMomentDensity ν p a
        ((copies k g h u).sampleSites (copiesGrid P k g h) x) ∂configurationVolume R k := by
  simp_rw [placed_power]
  rw [integral_sample _ _ _ (Plan.sample_measurable _ _)
    (copiesWeight_measurable _ hf) (copiesWeight_bound _ hb)]
  simp only [indexedDensity_fin]

def PairGap (g h : Fin 4) (f : Point 2 → ℝ) (δ : ℝ) : Prop :=
  ∀ x y, f x ≠ 0 → f y ≠ 0 → δ ≤ ‖act g x - act h y‖

theorem PairGap.slots {g h : Fin 4} (hg : PairGap g h f δ) {x y : Point 2}
    (hx : f x ≠ 0) (hy : f y ≠ 0) {i j : Fin 2} (hne : i ≠ j) :
    δ ≤ ‖act (![g,h] i) x - act (![g,h] j) y‖ := by
  have he : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hg x y hx hy
  rw [norm_sub_rev]
  exact hg y x hy hx

theorem copies_good {g h : Fin 4} {u : Shift} (k : ℕ) (R : ℝ)
    (hδ : 0 < δ) (hg : PairGap g h f δ) (hu : ‖u‖ ≤ min 1 (δ/4)) :
    ∀ᵐ x ∂configurationVolume R k, copiesWeight k f x ≠ 0 →
      (copies k g h u).Good (δ/2) (2*(R+1)) x := by
  let q := copies k g h u
  have hu' (j : Fin (k*2)) : ‖q.shift j‖ ≤ min 1 (δ/4) :=
    (norm_le_pi_norm u (q.leg j).2).trans hu
  filter_upwards [ae_configuration R k] with x hx
  intro hw i j hij
  have hf (l : Fin k) : f (x l) ≠ 0 :=
    fun h => hw (Finset.prod_eq_zero (Finset.mem_univ l) h)
  have hb (j : Fin (k*2)) : ‖q.loc x j‖ ≤ R+1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hu' j).trans (min_le_left _ _)))
    rw [act_norm]
    exact hx.2 _
  have hd (he : (q.leg j).2 ≠ (q.leg i).2) : δ/2 ≤ ‖q.loc x j - q.loc x i‖ :=
    drift_gap ((hu' j).trans (min_le_right _ _)) ((hu' i).trans (min_le_right _ _))
      (hg.slots (hf (q.vertex j)) (hf (q.vertex i)) he)
  have he (hv : q.vertex i = q.vertex j) : (q.leg j).2 ≠ (q.leg i).2 :=
    fun h => hij (q.leg.injective (Prod.ext hv h.symm))
  refine ⟨?_, (norm_sub_le _ _).trans ((add_le_add (hb j) (hb i)).trans_eq (two_mul _).symm),
    fun hv => hd (he hv)⟩
  change q.loc x i ≠ q.loc x j
  by_cases hn : (q.leg j).2 = (q.leg i).2
  · change act (![g,h] (q.leg i).2) (x (q.vertex i)) + u (q.leg i).2 ≠
      act (![g,h] (q.leg j).2) (x (q.vertex j)) + u (q.leg j).2
    rw [hn]
    intro e
    have h' := congrArg (act (![g,h] (q.leg i).2)) (add_right_cancel e)
    rw [act_twice,act_twice] at h'
    exact he (hx.1 h') hn
  exact (sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hδ).trans_le (hd hn)))).symm

end StressTensor.Orbit
end
