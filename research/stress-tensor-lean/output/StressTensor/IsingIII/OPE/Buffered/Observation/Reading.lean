module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Chain.Extension
public import StressTensor.IsingIII.OPE.Buffered.Observation.Operator
public import StressTensor.IsingIII.OPE.Buffered.Observation.Permutation
public import StressTensor.IsingIII.OPE.Buffered.Observation.Polarization
public import StressTensor.IsingIII.OPE.Buffered.Observation.Side
public import StressTensor.IsingIII.OPE.Buffered.EqualTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! At fixed separated outer cuts, the marked tensor and the full
magnetic pair have the same exterior vectors. At equal magnetic times
use continuity of the separated reading and the damped operator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
open scoped Topology InnerProductSpace ComplexConjugate

variable {Λ : Type*} {n m : ℕ} {K : SeparatedKernel Λ} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} {Δ C : ℝ}

open UniqueCFT UniqueCFT.GNS.Spectrum QFTModel.Ising3D
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {mesh : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {p₀ : NormalizationTest} {ha : IsVanishingMesh mesh}
    (D : RealTime.Source h p₀ ha) (M : RealTime.Unit.Model μ R p₀)
    {J : JointField 2 (GNS.space R) Λ} {W : JointDistribution 2 Λ}
    (hY : ExtendsStress (D.joint M) J σ τ W) (hK : IsContinuation W K) (hread : Tube.Reads W K)
    {k : ℕ}

variable (a : (Fin k ⊕ Fin m) ≃ Fin n) (l : Fin n → Λ)
    {x : Config 2 n} {p : Point 2} {d r : ℝ}
    (hL : (pastBlock a l x).Before (p 0 - d))
    (hR : (futureBlock a l x).After (p 0 + d))

include hK hread hL hR in
theorem stress_reading (hd : 0 < d) (hsep : Function.Injective (Fin.cons p x)) (e : Point 2) :
    polarized K τ l x p e =
      ⟪Tube.Block.left hY.regular hY.represents (p 0-d) (pastBlock a l x),
        D.bare M (foot p) (Matrix.vecMulVec e e) hd hd
          (Tube.Block.right hY.regular hY.represents (p 0+d) (futureBlock a l x))⟫_ℂ := by
  refine polarized_eq D M hd _ _ (fun i j => ?_) e
  have ht := Tube.extension_matrix D M hY hread (Tube.agrees_stress D M hY i j)
    (single_cuts p hd) (show p 0 - d < p 0 + d by linarith only [hd]) hL hR
  dsimp only at ht
  rw [single_operator] at ht
  have hl : ![τ i j] = fun _ : Fin 1 => τ i j := by funext u; fin_cases u; rfl
  rw [single_permute hK a l x (τ i j) p hsep, hl]
  exact ht

include hK hread hL hR in
theorem forward_reading (hr : 0 < r) (hd : r ≤ d)
    (e : Point 2) (he : radius e = 1) (hp : 0 < e 0)
    (hsep : Function.Injective (Fin.cons (p - (r/2) • e) (Fin.cons (p + (r/2) • e) x))) :
    ((r ^ (2*Δ) : ℝ) : ℂ) * K (n+2) (Fin.cons σ (Fin.cons σ l))
      (Fin.cons (p - (r/2) • e) (Fin.cons (p + (r/2) • e) x)) =
      ⟪Tube.Block.left hY.regular hY.represents (p 0-d) (pastBlock a l x),
        dampedPair D M (foot p) e d d r
          (Tube.Block.right hY.regular hY.represents (p 0+d) (futureBlock a l x))⟫_ℂ := by
  have ht := Tube.extension_matrix D M hY hread (Tube.agrees_magnetic D M hY 2)
    (pair_cuts p e he hp hr hd) (show p 0 - d < p 0 + d by linarith only [hd,hr]) hL hR
  dsimp only at ht
  have hl : ![σ,σ] = fun _ : Fin 2 => σ := by funext u; fin_cases u <;> rfl
  rw [pair_permute hK a l x σ _ _ hsep, hl, ← pair_operator D M p e he hp hr hd,
    smul_apply, ← Complex.coe_smul, inner_smul_right]
  exact congrArg (((r ^ (2*Δ) : ℝ) : ℂ) * ·) ht

include hK hread hL hR in
theorem pair_reading (hr : 0 < r) (hd : 2*r < d)
    (hsep : ∀ u : Point 2, radius u = 1 →
      Function.Injective (Fin.cons (p + (r/2) • u) (Fin.cons (p - (r/2) • u) x)))
    (hc : ContinuousOn (fun u => pair Δ K σ l x p u r) {u | radius u = 1})
    (e : Point 2) (he : radius e = 1) :
    pair Δ K σ l x p e r =
      ⟪Tube.Block.left hY.regular hY.represents (p 0-d) (pastBlock a l x),
        dampedPair D M (foot p) e d d r
          (Tube.Block.right hY.regular hY.represents (p 0+d) (futureBlock a l x))⟫_ℂ := by
  let ξ := Tube.Block.left hY.regular hY.represents (p 0-d) (pastBlock a l x)
  let η := Tube.Block.right hY.regular hY.represents (p 0+d) (futureBlock a l x)
  have ht : ContinuousOn (fun u => ⟪ξ,dampedPair D M (foot p) u d d r η⟫_ℂ)
      {u | radius u = 1} :=
    continuousOn_const.inner ((dampedPair_continuous D M (foot p) hr hd hd).clm_apply
      continuousOn_const)
  refine eq_on_sphere hc ht ?_ e he
  intro u hu hu₀
  have hn : radius (-u) = 1 := by simpa [radius] using hu
  have hi (v : Point 2) (hv : radius v = 1) (hv₀ : 0 < v 0) :
      ((r ^ (2*Δ) : ℝ) : ℂ) * K (n+2) (Fin.cons σ (Fin.cons σ l))
        (Fin.cons (p - (r/2) • v) (Fin.cons (p + (r/2) • v) x)) =
        ⟪ξ,dampedPair D M (foot p) v d d r η⟫_ℂ := by
    apply forward_reading D M hY hK hread a l hL hR hr (by linarith only [hr,hd]) v hv hv₀
    have hv' : radius (-v) = 1 := by simpa [radius] using hv
    simpa only [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using hsep (-v) hv'
  rcases hu₀.lt_or_gt with hneg | hpos
  · have hn' := hi (-u) hn (neg_pos.mpr hneg)
    rw [dampedPair_neg D M _ _ _ _ hr, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hn'
    exact hn'
  rw [pair, pair_swap hK l x σ _ _ (hsep u hu)]
  exact hi u hu hpos

#check @stress_reading
#print axioms stress_reading
#check @forward_reading
#print axioms forward_reading
#check @pair_reading
#print axioms pair_reading

end StressTensor.IsingIII.OPE.Buffered.Observation
end
