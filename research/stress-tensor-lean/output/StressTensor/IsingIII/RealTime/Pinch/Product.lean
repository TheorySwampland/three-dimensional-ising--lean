module

public import StressTensor.IsingIII.RealTime.Pinch.Basic

/-! Finite left-to-right products preserve convergence on moving
vectors, without any assertion of operator norm convergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Pinch

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {l : Filter ι} {n : ℕ} {R : WightmanFamily 2}

theorem prod_tendsto (B : ι → Fin n → E →L[ℂ] E) (A : Fin n → E →L[ℂ] E)
    (h : ∀ a, ∀ {u : ι → E} {x : E}, Tendsto u l (𝓝 x) →
      Tendsto (fun i => B i a (u i)) l (𝓝 (A a x)))
    {u : ι → E} {x : E} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => (List.ofFn (B i)).prod (u i)) l (𝓝 ((List.ofFn A).prod x)) := by
  induction n with
  | zero =>
    simpa only [List.ofFn_zero, List.prod_nil, one_apply_eq_self] using hu
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    exact h 0 (ih (fun i a => B i a.succ) (fun a => A a.succ) (fun a => h a.succ))

theorem ordered_tendsto (P : Fin n → PointMatrix R) (f : ι → Fin n → 𝓢(Point 2, ℂ))
    {s t : Fin n → ℝ} (hs : ∀ a, 0 < s a) (ht : ∀ a, 0 < t a)
    (A : Fin n → GNS.space R →L[ℂ] GNS.space R)
    (h : ∀ a, ∀ {u : ι → GNS.space R} {x : GNS.space R}, Tendsto u l (𝓝 x) →
      Tendsto (fun i => sandwich (P a) (f i a) (hs a) (ht a) (u i)) l (𝓝 (A a x)))
    {u : ι → GNS.space R} {x : GNS.space R} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => ordered P (f i) hs ht (u i)) l (𝓝 ((List.ofFn A).prod x)) :=
  prod_tendsto (fun i a => sandwich (P a) (f i a) (hs a) (ht a)) A h hu

end StressTensor.IsingIII.RealTime.Pinch
end
