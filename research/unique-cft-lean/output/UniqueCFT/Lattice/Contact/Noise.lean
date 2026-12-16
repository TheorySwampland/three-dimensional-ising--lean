module

public import UniqueCFT.Lattice.Contact.HitCut

/-! Conditional on the spins, disjoint sets of orthogonal model
coordinates see independent Gaussian noise. The model may contain
zero directions and need not span the report space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory ProbabilityTheory Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace

variable {E B F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : Finset Site} {v : ↥D → E}

/-- A report test sees just the noise coordinates in a specified region. -/
def NoiseLocal (v : ↥D → E) (S : Finset ↥D) (f : E → ℝ) : Prop :=
  ∀ y z, (∀ i ∈ S, ⟪v i, y⟫ = ⟪v i, z⟫) → f y = f z

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private theorem integral_pullback {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y}
    (hp : MeasurePreserving p μ ν) {f : Y → ℝ} (hf : Measurable f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

/-- A whole-cell cut factors the noise integral into the two original
marginals. The deterministic shifts of the tests need not coincide. -/
theorem WholeCut.integral_mul {L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)} {S : Finset ↥D}
    (h : WholeCut L v S) {f g : E → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : NoiseLocal v S f) (hg : NoiseLocal v Sᶜ g) :
    (∫ z, f z * g z ∂stdGaussian E) =
      (∫ z, f z ∂stdGaussian E) * ∫ z, g z ∂stdGaussian E := by
  let a (x : F) := f (L.symm (WithLp.toLp 2 ((0 : B), x)))
  let b (x : B) := g (L.symm (WithLp.toLp 2 (x, (0 : F))))
  have ma : Measurable a := mf.comp (L.symm.continuous.measurable.comp
    ((MeasurableEquiv.toLp 2 (B × F)).measurable.comp (measurable_const.prodMk measurable_id)))
  have mb : Measurable b := mg.comp (L.symm.continuous.measurable.comp
    ((MeasurableEquiv.toLp 2 (B × F)).measurable.comp (measurable_id.prodMk measurable_const)))
  have ha (z : E) : f z = a (Gaussian.split L z).2 := by
    apply hf
    intro i hi
    rw [← L.inner_map_map, ← L.inner_map_map (v i) (L.symm _), L.apply_symm_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪exterior L v i, _⟫ + ⟪interiorSignal L v i, (Gaussian.split L z).2⟫ =
      ⟪exterior L v i, (0 : B)⟫ + ⟪interiorSignal L v i, (Gaussian.split L z).2⟫
    rw [h.inside i hi, inner_zero_left, inner_zero_left]
  have hb (z : E) : g z = b (Gaussian.split L z).1 := by
    apply hg
    intro i hi
    rw [← L.inner_map_map, ← L.inner_map_map (v i) (L.symm _), L.apply_symm_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪exterior L v i, (Gaussian.split L z).1⟫ + ⟪interiorSignal L v i, _⟫ =
      ⟪exterior L v i, (Gaussian.split L z).1⟫ + ⟪interiorSignal L v i, (0 : F)⟫
    rw [h.outside i (Finset.mem_compl.mp hi), inner_zero_left, inner_zero_left]
  calc
    _ = ∫ z, b (Gaussian.split L z).1 * a (Gaussian.split L z).2 ∂stdGaussian E := by
      simp_rw [ha, hb, mul_comm]
    _ = ∫ z, b z.1 * a z.2 ∂(stdGaussian B).prod (stdGaussian F) :=
      integral_pullback (Gaussian.measurePreserving_split L)
        ((mb.comp measurable_fst).mul (ma.comp measurable_snd))
    _ = _ := by
      rw [integral_prod_mul, ← integral_pullback (Gaussian.measurePreserving_split_fst L) mb,
        ← integral_pullback (Gaussian.measurePreserving_split_snd L) ma, mul_comm]
      simp_rw [ha, hb]

/-- Factorization for any finite family of disjoint supports. -/
theorem integral_prod_noiseLocal {ι : Type*} (hv : Signal.Orthogonal v)
    {I : Finset ι} {S : ι → Finset ↥D} {f : ι → E → ℝ}
    (hd : (I : Set ι).Pairwise fun i j => Disjoint (S i) (S j))
    (mf : ∀ i ∈ I, Measurable (f i)) (hf : ∀ i ∈ I, NoiseLocal v (S i) (f i)) :
    (∫ z, ∏ i ∈ I, f i z ∂stdGaussian E) =
      ∏ i ∈ I, ∫ z, f i z ∂stdGaussian E := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hm j hj := mf j (Finset.mem_insert_of_mem hj)
    have hn j hj := hf j (Finset.mem_insert_of_mem hj)
    have hrest : NoiseLocal v (S i)ᶜ (fun z => ∏ j ∈ I, f j z) := by
      intro z y hy
      refine Finset.prod_congr rfl fun j hj => hn j hj z y fun k hk => hy k ?_
      apply Finset.mem_compl.mpr
      have h := hd (Finset.mem_insert_self i I) (Finset.mem_insert_of_mem hj)
        (show i ≠ j from fun e => hi (e ▸ hj))
      exact fun hki => Finset.disjoint_left.mp h hki hk
    have hs : (I : Set ι) ⊆ (↑(insert i I) : Set ι) :=
      fun _ h => Finset.mem_insert_of_mem h
    simp_rw [Finset.prod_insert hi]
    rw [(wholeCut_exteriorSpan hv (S i)).integral_mul (mf i (Finset.mem_insert_self _ _))
      (Finset.measurable_fun_prod I hm) (hf i (Finset.mem_insert_self _ _)) hrest,
      ih (hd.mono hs) hm hn]

end UniqueCFT.Observation.Gibbs
end
