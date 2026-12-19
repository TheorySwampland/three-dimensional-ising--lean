module

public import StressTensor.IsingIII.RealTime.Chain.Euclidean
public import StressTensor.IsingIII.RealTime.Form

/-! At imaginary times the real-time gap factors evaluate the original
separated mixed kernel. Each stress component contributes its two-index
Wick phase. No scalar factor is needed at a magnetic slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (M : Unit.Model μ R p) (D : Source h p ha) {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {k m n : ℕ}

def slotPhase (i j : Fin k → Fin 3) : Fin k ⊕ Fin m → ℂ :=
  Sum.elim (fun u => phase (i u) (j u)) (fun _ => 1)

def wickLetter (i j : Fin k → Fin 3) (u : Fin k ⊕ Fin m) (q : Point 2)
    {l r : ℝ} (hl : l < q 0) (hr : q 0 < r) : GNS.space R →L[ℂ] GNS.space R :=
  match u with
  | .inl v => D.gap M (foot q) (i v) (j v) (sub_pos.mpr hl) (sub_pos.mpr hr)
  | .inr _ => magnetic h ha M (foot q) (sub_pos.mpr hl) (sub_pos.mpr hr)

def wick (x : Config 2 k) (y : Config 2 m) (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ) (hb : Between (Sum.elim x y) e b) :
    GNS.space R →L[ℂ] GNS.space R :=
  (List.ofFn fun a => wickLetter M D i j (e a) (Sum.elim x y (e a)) (hb a).1 (hb a).2).prod

theorem wickLetter_eq (i j : Fin k → Fin 3) (u : Fin k ⊕ Fin m) (q : Point 2)
    {l r : ℝ} (hl : l < q 0) (hr : q 0 < r) :
    wickLetter M D i j u q hl hr =
      slotPhase i j u • letter M D (fun v => component (i v) (j v)) u q hl hr := by
  cases u with
  | inl v => rfl
  | inr v => simp only [wickLetter, slotPhase, Sum.elim_inr, letter, one_smul]

theorem prod_smul (w : Fin n → ℂ) (A : Fin n → GNS.space R →L[ℂ] GNS.space R) :
    (List.ofFn fun i => w i • A i).prod =
      (∏ i, w i) • (List.ofFn A).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, List.ofFn_succ (f := A),
      List.prod_cons, ih (fun i => w i.succ) (fun i => A i.succ), smul_mul_assoc,
      mul_smul_comm, smul_smul]

theorem wick_eq (x : Config 2 k) (y : Config 2 m) (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ) (hb : Between (Sum.elim x y) e b) :
    wick M D x y i j e b hb = (∏ v, phase (i v) (j v)) •
      euclidean M D x y (fun v => component (i v) (j v)) e b hb := by
  simp only [wick, euclidean, wickLetter_eq]
  rw [prod_smul (fun a => slotPhase i j (e a)), e.prod_comp (slotPhase i j),
    Fintype.prod_sum_type]
  simp only [slotPhase, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one]

theorem wick_kernel (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ)
    (hb : Between (Sum.elim x y) e b) :
    ⟪GNS.vacuum R, wick M D x y i j e b hb (GNS.vacuum R)⟫_ℂ =
      (∏ v, phase (i v) (j v)) * (T.kernel k m x y (fun v => component (i v) (j v)) : ℂ) := by
  rw [wick_eq, smul_apply, inner_smul_right, euclidean_kernel M D hℓ hT]

theorem wick_back (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ)
    (hb : Between (Sum.elim x y) e b) :
    (∏ v, phase (i v) (j v))⁻¹ * ⟪GNS.vacuum R, wick M D x y i j e b hb (GNS.vacuum R)⟫_ℂ =
      (T.kernel k m x y (fun v => component (i v) (j v)) : ℂ) := by
  have hp : (∏ v, phase (i v) (j v)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ =>
    norm_ne_zero_iff.mp ((phase_norm (i v) (j v)).trans_ne one_ne_zero)
  rw [wick_kernel M D hℓ hT, inv_mul_cancel_left₀ hp]

end StressTensor.IsingIII.RealTime.Chain
end
