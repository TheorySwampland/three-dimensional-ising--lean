module

public import NonzeroQFT.SpectralPacketNative
public import NonzeroQFT.SpectralPacketBernstein

/-! Polarization of the spatial packet matrix before constructing its joint spectral law. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom
open scoped ComplexOrder NNReal

/-- The same vector polarizes the finite orbit matrix at every displacement. -/
def packetMatrixQuadratic {G X : Type*} [Fintype G] (K : ℝ → X → G → G → ℂ)
    (b : G → ℂ) (t : ℝ) (x : X) : ℂ := ∑ g, ∑ h, star (b g) * b h * K t x g h

private theorem packetMatrixQuadratic_sum {G X : Type*} [Fintype G] [AddCommGroup X]
    (K : ℝ → X → G → G → ℂ) (b : G → ℂ) {ι : Type} [Fintype ι]
    (t : ι → ι → ℝ) (y : ι → X) (d : ι → ℂ) :
    (∑ i : ι × G, ∑ j : ι × G, star (d i.1 * b i.2) * (d j.1 * b j.2) *
      K (t i.1 j.1) (y j.1 - y i.1) i.2 j.2) =
    ∑ i, ∑ j, star (d i) * d j * packetMatrixQuadratic K b (t i j) (y j - y i) := by
  simp only [Fintype.sum_prod_type, packetMatrixQuadratic]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, star_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- The spatial quadratic form inherits delayed Hankel positivity. Reversing the
sample positions matches the convention used for positive definite functions. -/
theorem HasSpatialPacketPositivity.scalar {G X : Type} [Fintype G] [AddCommGroup X]
    {K : ℝ → X → G → G → ℂ} (hK : HasSpatialPacketPositivity K) (b : G → ℂ) :
    SpaceTimeHankelPositive (packetMatrixQuadratic K b) := by
  intro ι _ s hs x d t ht
  let u (i : ι) := t/2 + s i
  have h := hK (ι × G) (fun i => d i.1 * b i.2) (fun i => u i.1)
    (fun i => add_nonneg (div_nonneg ht (by norm_num)) (hs i.1)) (fun i => -x i.1) Prod.snd
  have eqn := packetMatrixQuadratic_sum K b (fun i j => u i + u j) (fun i => -x i) d
  dsimp only at h
  rw [eqn] at h
  have hu (i j : ι) : u i + u j = t + s i + s j := by unfold u; ring
  simpa only [hu, neg_sub_neg, Complex.nonneg_iff, eq_comm (a := (0 : ℝ))] using And.intro h.2 h.1

/-- Every finite sum of translated orbit polynomials has a scalar energy law. -/
def HasSpatialPacketEnergies {G X : Type*} [Sub X] (K : ℝ → X → G → G → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℂ) (y : ι → X) (g : ι → G),
    ∃ ρ : FiniteMeasure ℝ≥0, ∀ t : ℝ, 0 ≤ t →
      (∑ i, ∑ j, star (d i) * d j * K t (y j - y i) (g i) (g j)) =
        ((∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ)

/-- At each displacement, four positive wave-packet laws give a fixed polarization
representing the ordinary spatial matrix coefficient for every nonnegative time. -/
theorem HasSpatialPacketEnergies.laplaceCombination {G X : Type} [Fintype G] [AddCommGroup X]
    {K : ℝ → X → G → G → ℂ} (hK : HasSpatialPacketEnergies K) (b : G → ℂ) (x : X) :
    ∃ (ρ : Fin 4 → FiniteMeasure ℝ≥0) (c : Fin 4 → ℂ), ∀ t : ℝ, 0 ≤ t →
      packetMatrixQuadratic K b t x =
        ∑ i, c i * ((∫ E : ℝ≥0, Real.exp (-t * E) ∂(ρ i).toMeasure : ℝ) : ℂ) := by
  let y : Fin 2 → X := ![0,x]
  let phase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
  let d (k : Fin 4) : Fin 2 → ℂ := ![1, phase k]
  have h (k : Fin 4) := hK (Fin 2 × G) (fun i => d k i.1 * b i.2) (fun i => y i.1) Prod.snd
  choose ρ hρ using h
  let c : Fin 4 → ℂ := ![(1:ℂ)/4, -1/4, -Complex.I/4, Complex.I/4]
  refine ⟨ρ, c, fun t ht => ?_⟩
  have heq (k : Fin 4) := (packetMatrixQuadratic_sum K b (fun _ _ : Fin 2 => t) y (d k)).symm.trans
    (hρ k t ht)
  simp_rw [← heq]
  simp [Fin.sum_univ_succ, y, d, c, phase]
  ring_nf
  simp [Complex.I_sq]
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
