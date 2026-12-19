module

public import StressTensor.IsingIII.Tilt.Change.Pair
public import StressTensor.IsingIII.Tilt.Extension

/-! One choice of finitely many background words suffices for both
kernels. The angular neighborhood is chosen before the points, the
direction of polarization and the scalar pair separation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (ExtendsStress IsContinuation SeparatedKernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct (pair polarized)

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}
variable {J₀ : JointField 2 H RealTime.Label} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {K : SeparatedKernel Λ}
variable {Δ : ℝ}

theorem change_axis_of_marked (hr : J.Represents W) (hs : JointSpectralSupport W)
    (hc : Marked J σ τ) (hK : IsContinuation W K) (n : ℕ) (l : Fin n → Λ) (v : Circle) :
    ∃ (m : ℕ) (k : Fin m → Fin n → Λ) (coef : Fin m → ℝ → ℂ),
      ∀ᶠ t : ℝ in 𝓝 0,
        (∀ (x : Config 2 n) (p e : Point 2) (r : ℝ),
          Function.Injective (Fin.cons (p + (r/2) • e) (Fin.cons (p - (r/2) • e) x)) →
          pair Δ K σ l x p e r =
            ∑ b, coef b t * pair Δ K σ (k b) (rotate v t ∘ x) (rotate v t p) (rotate v t e) r) ∧
        (∀ (x : Config 2 n) (p e : Point 2), Function.Injective (Fin.cons p x) →
          polarized K τ l x p e =
            ∑ b, coef b t * polarized K τ (k b) (rotate v t ∘ x) (rotate v t p) (rotate v t e)) := by
  obtain ⟨U, hu, hf⟩ := hc v
  obtain ⟨s, ha⟩ := exists_action hf l
  have h₁ := ha.pair_rotation hr hs (fun t => (hu t).1) hK (fun t => (hu t).2.1) Δ
  have h₂ := ha.polarized_rotation hr hs (fun t => (hu t).1) hK (fun t => (hu t).2.2)
  let I := ∀ i, Fin (s i).m
  let d := (Fintype.equivFin I).symm
  let k := fun b i => (s i).k (d b i)
  let coef := fun b (t : ℝ) => ∏ i, (s i).d (d b i) ((t : ℂ) * Complex.I)
  have he (t : ℝ) (f : (Fin n → Λ) → ℂ) :
      evaluate s ((t : ℂ) * Complex.I) f = ∑ b, coef b t * f (k b) :=
    (d.sum_comp fun a : I => (∏ i, (s i).d (a i) ((t : ℂ) * Complex.I)) *
      f (fun i => (s i).k (a i))).symm
  refine ⟨_, k, coef, ?_⟩
  filter_upwards [h₁, h₂] with t ht ht'
  exact ⟨fun x p e r hx => (ht x p e r hx).trans (he t _),
    fun x p e hx => (ht' x p e hx).trans (he t _)⟩

/-- The real-time stress extension supplies the required common boost. -/
theorem change_axis (hY : ExtendsStress J₀ J σ τ W) (hK : IsContinuation W K)
    (n : ℕ) (l : Fin n → Λ) (v : Circle) :
    ∃ (m : ℕ) (k : Fin m → Fin n → Λ) (coef : Fin m → ℝ → ℂ),
      ∀ᶠ t : ℝ in 𝓝 0,
        (∀ (x : Config 2 n) (p e : Point 2) (r : ℝ),
          Function.Injective (Fin.cons (p + (r/2) • e) (Fin.cons (p - (r/2) • e) x)) →
          pair Δ K σ l x p e r =
            ∑ b, coef b t * pair Δ K σ (k b) (rotate v t ∘ x) (rotate v t p) (rotate v t e) r) ∧
        (∀ (x : Config 2 n) (p e : Point 2), Function.Injective (Fin.cons p x) →
          polarized K τ l x p e =
            ∑ b, coef b t * polarized K τ (k b) (rotate v t ∘ x) (rotate v t p) (rotate v t e)) :=
  change_axis_of_marked hY.represents hY.spectral (marked_iff.mpr hY.boosts) hK n l v

set_option pp.proofs true

#check @rotate_cons
#print axioms rotate_cons
#check @Action.pair_rotation
#print axioms Action.pair_rotation
#check @Action.polarized_rotation
#print axioms Action.polarized_rotation
#check @change_axis_of_marked
#print axioms change_axis_of_marked
#check @change_axis
#print axioms change_axis

end StressTensor.IsingIII.Tilt
end
