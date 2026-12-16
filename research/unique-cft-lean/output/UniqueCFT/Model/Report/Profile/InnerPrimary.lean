module

public import UniqueCFT.Model.Report.Profile.InnerFrame
public import UniqueCFT.Model.Report.Null.PairFrame
public import UniqueCFT.Lattice.Report.Profile.ManyLimit

/-! The scalar summand in the free energy-three slot is the original
many-point kernel with one scalar input replaced. We compare the
finite-grid values before using uniqueness of the two limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Filter Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Profile
open Arc (Mark Position meanToMark markToMean)
open Arc.Far
open scoped Classical TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    {T : Arc.Reading B n P.menu.A}
    {τ : Type*} [Fintype τ]

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000


open Spatial

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (M : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)

include hq hp ho hspin hg

theorem primary_iterate (k : ℕ) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    ((Frame.transfer G 3).toContinuousLinearMap^k) (scalarFrame hμ hcf A y) =
      scalarFrame hμ hcf A ((G.pairTransfer.toLinearMap^k) y) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ',pow_succ' G.pairTransfer.toLinearMap,mul_apply_eq_comp,
      mul_apply_eq_comp,ih]
    exact G.pair_transfer M hq hp ho hspin hg _

private theorem primary_input {e : ℝ} (he : 3 = e) (j : ℕ)
    (u : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Frame.input G e (((Frame.transfer G e).symm.toContinuousLinearMap^j)
      (frameCast he (scalarFrame hμ hcf A u))) =
      G.pairSection ((G.pairTransfer.symm.toLinearMap^j) u) := by
  subst e
  change Frame.input G 3 (((Frame.transfer G 3).symm.toContinuousLinearMap^j)
    (scalarFrame hμ hcf A u)) = _
  rw [G.pair_inverse_pow M hq hp ho hspin hg,G.pair_input]

variable [DecidableEq τ] [Nontrivial τ]

theorem inner_primary
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
      P.menu.flip ψ ℓ)
    (l : A →ₗ[ℝ] ℝ) {x : Config τ} (hx : x ∈ (separation τ).region)
    {K₀ : (τ → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) → A}
    (hK : ManyLimit ℓ G.pairSection G.pairTransfer n x K₀)
    (v : τ → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) (i : τ) (k : ℕ)
    (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    innerEval (fun j => scalarFrame hμ hcf A (v j)) i 3
      (Rigidity.Profile.kernel n (realCoupling G (innerLevel i 3))
        (realTable G ℓ l (innerLevel i 3)) x)
      (((Frame.transfer G 3).toContinuousLinearMap^k) (scalarFrame hμ hcf A y)) =
      l (K₀ (Function.update v i ((G.pairTransfer.toLinearMap^k) y))) := by
  rw [primary_iterate G M hq hp ho hspin hg,innerEval_apply]
  have H := critical_real G hq hp (Arc.report_matches B D q) ho hℓ l (innerLevel i 3)
  apply tendsto_nhds_unique ((H.limit hx).eval_const _)
  refine (hK (Function.update v i ((G.pairTransfer.toLinearMap^k) y)) l).congr fun j => ?_
  rw [real_normalized]
  apply congrArg l
  apply congrArg ℓ
  apply congrArg bundle
  funext t
  by_cases ht : t = i
  · subst t
    rw [Function.update_self,Function.update_self,
      primary_input G M hq hp ho hspin hg]
  rw [Function.update_of_ne ht,Function.update_of_ne ht]
  simp only [innerArgs,dite_eq_right ht,primary_input G M hq hp ho hspin hg]

end UniqueCFT.Report.Profile
end
