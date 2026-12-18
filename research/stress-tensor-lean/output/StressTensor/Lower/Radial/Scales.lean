module

public import StressTensor.Lower.Radial.Affine
public import StressTensor.Lower.Radial.DoubleOrder
public import StressTensor.Ward.Limit

/-! Passage to finite order at the ordered two-scale limit of the
actual affine cell. This only uses the stated pointwise limit on the
common compact support. The width and mesh remain independent. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (coarse affineCut)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ω : ℝ}
    {m : ℕ} {f : Fin m → RealTest} {K : Set (Point 2)} {L : (Point 2 → Tensor) → ℝ}

theorem scales_neBot : Ward.scales.NeBot := curry_neBot _ _

theorem double_scales {b d : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝[>] 0)) (hd : Tendsto d atTop (𝓝[>] 0)) :
    Tendsto (fun n : ℕ × ℕ => (b n.1,d n.2)) double Ward.scales := by
  intro s hs
  exact mem_curry_iff.mpr ((hb.eventually (mem_curry_iff.mp hs)).mono
    fun _ hh => hd.eventually hh)

/-- Restrict the two real variables to two independent sequences, then
apply residual boundedness. No diagonal mesh rate is chosen. -/
theorem scales_local {F : ℝ × ℝ → (Point 2 → Tensor) → ℝ} (hK : IsCompact K)
    (h : ∀ h a : ℝ, 0 < h → 0 < a → ∃ N, Local (F (h,a)) K N)
    (ht : ∀ H, Test K H → Tendsto (fun x => F x H) Ward.scales (𝓝 (L H))) :
    ∃ N, Local L K N := by
  obtain ⟨b,_,hp,hb⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hd : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,Eventually.of_forall hp⟩
  exact double_local (F := fun i => F (b i.1,b i.2)) hK
    (fun _ => h _ _ (hp _) (hp _)) (fun H hH => (ht H hH).comp (double_scales hd hd))

theorem affine_limit (hf : IsCompactFamily f) (hK : IsCompact K)
    (ht : ∀ H, Test K H → Tendsto
      (fun x => affineCut ν z (coarse ν ω x.1) (Ward.project H) f 0 x.2)
      Ward.scales (𝓝 (L H))) : ∃ N, Local L K N :=
  scales_local (F := fun x H => affineCut ν z (coarse ν ω x.1) (Ward.project H) f 0 x.2)
    hK (fun h _ _ ha => ⟨0,coarse_local ν z hf ω h ha hK⟩) ht

theorem scales_symmetric {A : ℝ × ℝ → (Point 2 → Tensor) → ℝ}
    (hK : IsCompact K)
    (hA : ∀ h a : ℝ, 0 < h → 0 < a → Bump.Uniform.LocalLinear (A (h,a)) K ∧
      ∃ N, Mollifier.Order (A (h,a)) K N)
    (ht : ∀ H, IsTensorTest H → tsupport H ⊆ K → Tendsto (fun x => A x H) Ward.scales (𝓝 (L H))) :
    Bump.Uniform.LocalLinear L K ∧ ∃ N, Mollifier.Order L K N := by
  obtain ⟨b,_,hp,hb⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hd : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,Eventually.of_forall hp⟩
  let F := fun (i : ℕ × ℕ) => A (b i.1,b i.2)
  have h (i : ℕ × ℕ) : Bump.Uniform.LinearOn (F i) K false ∧ Bump.Uniform.FiniteOrder (F i) K false := by
    obtain ⟨hl,ho⟩ := hA _ _ (hp i.1) (hp i.2)
    exact ⟨hl.linearOn,Bump.Uniform.order_iff.mpr ho⟩
  obtain ⟨hl,ho⟩ := double_order (F := F) (L := L) hK h
    (fun H hH => (ht H hH.smooth hH.support).comp (double_scales hd hd))
  exact ⟨fun _ _ hH hG h₁ h₂ => hl _ _ (Bump.Uniform.test_of_support hH h₁)
    (Bump.Uniform.test_of_support hG h₂), Bump.Uniform.order_iff.mp ho⟩

/-- If the limit is given on all symmetric tests, its order estimate
and linearity hold there as well. -/
theorem affine_symmetric (hf : IsCompactFamily f) (hK : IsCompact K)
    (ht : ∀ H, IsTensorTest H → tsupport H ⊆ K → Tendsto
      (fun x => affineCut ν z (coarse ν ω x.1) (Ward.project H) f 0 x.2)
      Ward.scales (𝓝 (L H))) :
    Bump.Uniform.LocalLinear L K ∧ ∃ N, Mollifier.Order L K N := by
  refine scales_symmetric (A := fun x H =>
    affineCut ν z (coarse ν ω x.1) (Ward.project H) f 0 x.2) hK ?_ ht
  intro h _ _ ha
  obtain ⟨hl,ho⟩ := affine_order ν z (Contact.coarse_covariant ν ω h) hf 0 ha hK
  exact ⟨hl,0,ho⟩

end StressTensor.Lower.Radial
end
