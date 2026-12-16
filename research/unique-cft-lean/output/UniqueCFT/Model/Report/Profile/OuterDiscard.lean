module

public import UniqueCFT.Model.Report.Profile.OuterIntegral
public import UniqueCFT.Lattice.Report.Arc.Far.OuterRadius
public import UniqueCFT.Analysis.Rigidity.Ward.DiscardExterior
import Mathlib.Tactic.Positivity

/-! For a fixed lattice configuration the continuum radius is
constant along the volume offset. Eliminate all higher levels and
read the stationary energy-three contribution. -/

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

open Rigidity.Ward (Discard Offset)

private theorem constant_power {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {C : E →L[ℝ] E} {x : E}
    (L : E →L[ℝ] W →L[ℝ] ℝ) (hn : 2 ≤ n)
    (he : C x = ((n:ℝ)^3)⁻¹ • x) (k : ℕ) : ((n:ℝ)^k)^3 • L ((C^k) x) = L x := by
  have hr := base_pos hn
  have hp : (C^k) x = (((n:ℝ)^3)⁻¹)^k • x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he,smul_smul,pow_succ _ k]
  rw [hp,map_smul,inv_pow,show ((n:ℝ)^k)^3 = ((n:ℝ)^3)^k by
    rw [←pow_mul,←pow_mul,Nat.mul_comm],smul_inv_smul₀ (by positivity)]

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

theorem outerEval_constant (v : τ → Frame A hμ hcf 3) (V : Arc.Local A P.menu.A)
    (he : Frame.transfer G 3 (Frame.output G 3 V) = ((n:ℝ)^3)⁻¹ • Frame.output G 3 V)
    (k : ℕ) :
    ((n:ℝ)^k)^3 • outerEval G v V 3 k = outerSlot v 3 (Frame.output G 3 V) :=
  constant_power (C := (Frame.transfer G 3).toContinuousLinearMap)
    (x := Frame.output G 3 V) (W := OuterTable A hμ hcf τ 3) (outerSlot v 3) hn he k

variable [DecidableEq τ] [Nontrivial τ] {χ : Arc.Position → ℝ} {r : ℝ} {d : ℕ}
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)
    (hV : Fourth ℓ V) (hz : ∀ e < 3, (G.marker e).L V = 0)
    (l : A →ₗ[ℝ] ℝ) (v : τ → Frame A hμ hcf 3) (hχ : Cutoff χ r)

include hq hc ht ho hℓ hV hz hχ

theorem outer_discard {m : ℕ} {z : Grid (τ × Fin 3)}
    (he : Frame.transfer G 3 (Frame.output G 3 V) = ((n:ℝ)^3)⁻¹ • Frame.output G 3 V)
    (hd : 0 < d) (hx : site n m z ∈ (separation τ).region) :
    Discard (fun k j i =>
      let a := k+i+j
      let b := k/(d+1)+i
      let x := site n m z
      let y := cell n a x
      (∑' t, exterior χ (site n a y) ((n:ℝ)^b/(n:ℝ)^a) (site n a t) *
        far_sample (outerLegs G v) ℓ l V a y t) -
      outerSlot v 3 (Frame.output G 3 V)
        (outerIntegral G ℓ l χ 3 x (((n:ℝ)⁻¹)^(k-k/(d+1)+j)))) := by
  let x := site n m z
  let Y := fun a => cell n a x
  let ε := fun k j : ℕ => ((n:ℝ)⁻¹)^(k-k/(d+1)+j)
  let u : Offset ℝ := fun k j i =>
    let a := k+i+j
    ∑' t, exterior χ (site n a (Y a)) ((n:ℝ)^(k/(d+1)+i)/(n:ℝ)^a) (site n a t) *
      far_sample (outerLegs G v) ℓ l V a (Y a) t
  let I := fun e k j => outerIntegral G ℓ l χ e x (ε k j)
  let w' : Offset ℝ := fun k j _ => outerSlot v 3 (Frame.output G 3 V) (I 3 k j)
  let L := fun e (a : ℕ) => ((n:ℝ)^a)^3 • outerEval G v V e a
  obtain ⟨S,hS,h₁,h₂⟩ := outer_integrated G hq hc ht ho hℓ hV hz l v hχ
    (show 0 < 4*(d+1) by positivity)
  change Discard (u-w')
  refine Discard.exterior (W := OuterTable A hμ hcf τ) (L := L)
    (base_one hn) hS h₁ (fun e _ => ⟨_,outerEval_order G v V e⟩) I ?_ ?_
  · intro k j i
    unfold L w'
    rw [outerEval_constant G v V he]
  intro i j
  let a := fun k : ℕ => k+i+j
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun k => by unfold a; dsimp; omega) tendsto_id
  have hb : ∀ᶠ k in atTop, site n (a k) (Y (a k)) = x := outer_site hn i j m z
  have hy : Tendsto (fun k => site n (a k) (Y (a k))) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' (hb.mono fun _ hn' => hn'.symm)
  have hh := h₂ hx (ε := fun k => ε k j) ha hy
  refine (hh ?_).congr' ?_
  · filter_upwards [hb,outer_radius hn hd i j r hx] with k hk' h₀
    dsimp only
    rw [hk']
    exact h₀
  filter_upwards [hb] with k hk'
  dsimp only [u,I,L]
  rw [outer_radius_eq hn k d i j]
  simp only [a,Y,x] at hk'
  simp only [a,Y,x,hk',ε]

end UniqueCFT.Report.Profile
end
