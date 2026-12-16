module

public import UniqueCFT.Model.Report.Profile.OuterSample
public import UniqueCFT.Model.Report.Profile.OuterBound
public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorCompact
import Mathlib.Tactic.NormNum

/-! Finite-level expansion of the whole exterior response as
integrals of the marked continuum kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Filter Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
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

variable [DecidableEq τ] [Nontrivial τ] {χ : Arc.Position → ℝ} {r : ℝ} {d : ℕ}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)
    (hV : Fourth ℓ V) (hz : ∀ e < 3, (G.marker e).L V = 0)
    (l : A →ₗ[ℝ] ℝ) (v : τ → Frame A hμ hcf 3) (hχ : Cutoff χ r)

def outerIntegral (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (ℓ : Arc.Local A P.menu.A →ₗ[A] A) (l : A →ₗ[ℝ] ℝ) (χ : Arc.Position → ℝ)
    (e : ℝ) (x : Config τ) (ε : ℝ) : OuterTable A hμ hcf τ e :=
  ∫ z, exterior χ x ε z • Rigidity.Profile.kernel n (realCoupling G (outerLevel e))
    (realTable G ℓ l (outerLevel e)) (extend x z)

include hq hc ht ho hℓ hV hz hχ

theorem outer_integrated (hd : 0 < d) :
    ∃ S : Finset ℝ, 3 ∈ S ∧ (∀ e ∈ S, 3 ≤ e) ∧
      ∀ {x : Config τ}, x ∈ (separation τ).region →
      ∀ {k : ℕ → ℕ} {y : ℕ → Grid (τ × Fin 3)} {ε : ℕ → ℝ}, Tendsto k atTop atTop →
      Tendsto (fun j => site n (k j) (y j)) atTop (𝓝 x) →
      (∀ᶠ j in atTop,
        let x' := site n (k j) (y j)
        let H := (n:ℝ)^(k j)
        0 < ε j ∧ H ≤ (H*ε j)^d ∧ ‖x'‖ + r*ε j ≤ H ∧ (r+1)*ε j ≤ (separation τ).val x') →
      Tendsto (fun j =>
        let x' := site n (k j) (y j)
        let H := (n:ℝ)^(k j)
        (∑' z, exterior χ x' (ε j) (site n (k j) z) *
          far_sample (outerLegs G v) ℓ l V (k j) (y j) z) -
        ∑ e ∈ S, (H^3 • outerEval G v V e (k j)) (outerIntegral G ℓ l χ e x' (ε j)))
        atTop (𝓝 0) := by
  obtain ⟨U,D',hU,hD⟩ := G.far_series hq hc hℓ hV hz l (inverseMark G 3)
    (fun i => Frame.coord A hμ hcf 3 (v i)) hχ hχ hd
  let S := insert (3:ℝ) (retainedLevels hμ hcf 3 D')
  have hS (e) (he : e ∈ S) : 3 ≤ e := by
    rcases Finset.mem_insert.mp he with rfl | h'
    · exact le_rfl
    exact (level_range hμ hcf h').1
  refine ⟨S,Finset.mem_insert_self _ _,hS,?_⟩
  intro x hx k y ε hm hy hw
  let N := fun j => ∑' z, exterior χ (site n (k j) (y j)) (ε j) (site n (k j) z) *
    far_sample (outerLegs G v) ℓ l V (k j) (y j) z
  let f := fun e j => far_sample (outerLegs G v) ℓ l
    ((G.marker e).M ((G.marker e).L V)) (k j) (y j)
  refine exterior_compact (V := OuterTable A hμ hcf τ) (D := S)
    (C := fun e => realCoupling G (outerLevel e))
    (f := fun e => realTable G ℓ l (outerLevel e)) (L := outerEval G v V)
    (N := N) (ε := ε) (y := y)
    (fun e _ => critical_real G hq hc ht ho hℓ l (outerLevel e))
    hχ hχ hn hU hd ?_ hm hw hx hy
    (fun e he Y => outer_bound G hq hc ht ho hℓ l (hS e he) (S := Y)) f
    (.of_forall fun j e _ z => outerSample G v ℓ l V e (k j) (y j) z)
    (hD hm hw)
  intro e he
  refine ⟨_,_,?_,outerEval_order G v V e⟩
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hS e he))
    (Real.log_pos (base_one hn)).le

end UniqueCFT.Report.Profile
end
