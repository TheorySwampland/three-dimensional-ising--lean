module

public import StressTensor.IsingIII.RealTime.Pinch.Slot
public import StressTensor.IsingIII.RealTime.Pinch.Product

/-! Simultaneous removal of all spacetime windows in a strictly
time-ordered mixed word. The same cuts determine both heat gaps at
each insertion and the Euclidean chain in the original normalization. -/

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

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (M : Unit.Model μ R p) (D : Source h p ha)
    {k m n : ℕ} {ι : Type*} {l : Filter ι} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

theorem wick_moving (x : Config 2 k) (y : Config 2 m) (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ) (hb : Chain.Between (Sum.elim x y) e b)
    {r : ι → Fin n → ℝ} {c : ι → Fin n → Place} {u : ι → GNS.space R} {ξ : GNS.space R}
    (hr : ∀ a, Tendsto (fun o => r o a) l (𝓝[>] 0))
    (hc : ∀ a, Tendsto (fun o => c o a) l (𝓝 (foot (Sum.elim x y (e a)))))
    (hu : Tendsto u l (𝓝 ξ)) :
    Tendsto (fun o => ordered (fun a => matrix M D i j (e a))
      (fun a => window (r o a) (c o a))
      (fun a => sub_pos.mpr (hb a).1) (fun a => sub_pos.mpr (hb a).2) (u o))
      l (𝓝 (Chain.wick M D x y i j e b hb ξ)) :=
  ordered_tendsto (fun a => matrix M D i j (e a)) (fun o a => window (r o a) (c o a))
    (fun a => sub_pos.mpr (hb a).1) (fun a => sub_pos.mpr (hb a).2)
    (fun a => Chain.wickLetter M D i j (e a) (Sum.elim x y (e a)) (hb a).1 (hb a).2)
    (fun a => slot_tendsto M D i j (e a) _ (hb a).1 (hb a).2 (hr a) (hc a)) hu

theorem wick_tendsto (x : Config 2 k) (y : Config 2 m) (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ) (hb : Chain.Between (Sum.elim x y) e b)
    (ξ : GNS.space R) :
    Tendsto (fun ε => ordered (fun a => matrix M D i j (e a))
      (fun a => window ε (foot (Sum.elim x y (e a))))
      (fun a => sub_pos.mpr (hb a).1) (fun a => sub_pos.mpr (hb a).2) ξ)
      (𝓝[>] 0) (𝓝 (Chain.wick M D x y i j e b hb ξ)) :=
  wick_moving M D x y i j e b hb (r := fun ε _ => ε)
    (c := fun _ a => foot (Sum.elim x y (e a))) (u := fun _ => ξ)
    (fun _ => tendsto_id) (fun _ => tendsto_const_nhds) tendsto_const_nhds

theorem wick_kernel (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m) (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ) (hb : Chain.Between (Sum.elim x y) e b) :
    Tendsto (fun ε => ⟪GNS.vacuum R, ordered (fun a => matrix M D i j (e a))
      (fun a => window ε (foot (Sum.elim x y (e a))))
      (fun a => sub_pos.mpr (hb a).1) (fun a => sub_pos.mpr (hb a).2) (GNS.vacuum R)⟫_ℂ)
      (𝓝[>] 0) (𝓝 ((∏ v, phase (i v) (j v)) *
        (T.kernel k m x y (fun v => component (i v) (j v)) : ℂ))) := by
  rw [← Chain.wick_kernel M D hℓ hT x y i j e b hb]
  exact tendsto_const_nhds.inner (𝕜 := ℂ) (wick_tendsto M D x y i j e b hb (GNS.vacuum R))

theorem wick_back (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m) (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ) (hb : Chain.Between (Sum.elim x y) e b) :
    Tendsto (fun ε => (∏ v, phase (i v) (j v))⁻¹ *
      ⟪GNS.vacuum R, ordered (fun a => matrix M D i j (e a))
      (fun a => window ε (foot (Sum.elim x y (e a))))
      (fun a => sub_pos.mpr (hb a).1) (fun a => sub_pos.mpr (hb a).2) (GNS.vacuum R)⟫_ℂ)
      (𝓝[>] 0) (𝓝 (T.kernel k m x y (fun v => component (i v) (j v)) : ℂ)) := by
  rw [← Chain.wick_back M D hℓ hT x y i j e b hb]
  exact tendsto_const_nhds.mul
    (tendsto_const_nhds.inner (𝕜 := ℂ) (wick_tendsto M D x y i j e b hb (GNS.vacuum R)))

end StressTensor.IsingIII.RealTime.Pinch
end
