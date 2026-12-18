module

public import StressTensor.Mollifier.Jet
public import StressTensor.Mollifier.Derivative

/-! The window integral identity in every derivative coordinate.
A test reading bounded on a single compact set can therefore be passed
through the translation integral without a global continuity assumption. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology ContDiff Pointwise

variable {H : Point 2 → Tensor} {L : (Point 2 → Tensor) → ℝ}
    {K : Set (Point 2)} {N : ℕ} {φ : RealTest} {δ : ℝ}

theorem window_iterated (φ : RealTest) (H : Point 2 → Tensor) (t x : Point 2)
    (i j : Fin 3) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => window φ H t y i j) x =
      H t i j • iteratedFDeriv ℝ n φ (x-t) := by
  have hc : ContDiff ℝ n (fun y => φ (y-t)) :=
    (φ.smooth n).comp (contDiff_id.sub contDiff_const)
  rw [show (fun y => window φ H t y i j) = (fun y => H t i j • φ (y-t)) from
    funext fun y => mul_comm _ _,iteratedFDeriv_const_smul_apply' hc.contDiffAt,
    iteratedFDeriv_comp_sub]

theorem smear_iterated (hH : IsTensorTest H) (hφ : IsUnitBumpAt φ 0 δ)
    (i j : Fin 3) (n : ℕ) (x : Point 2) :
    iteratedFDeriv ℝ n (fun y => smear φ H y i j) x =
      ∫ t, H t i j • iteratedFDeriv ℝ n φ (x-t) := by
  let f : RealTest := (entry_compact hH.1 i j).toSchwartzMap (hH.2.2 i j)
  have hs : (fun y => smear φ H y i j) = smooth f φ := by
    funext y
    change smooth φ (fun t => H t i j) y = _
    rw [smooth_swap,smooth_eq]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  rw [hs,smooth_iterated _ hφ.hasCompactSupport (φ.smooth ⊤)]
  rfl

local instance jetComplete (K : Set (Point 2)) [CompactSpace K] (N : ℕ) :
    CompleteSpace (Jet K N) := by
  unfold Jet
  refine @Pi.complete _ _ _ ?_
  intro i
  refine @Pi.complete _ _ _ ?_
  intro j
  exact inferInstance

abbrev IntegrableMap {E : Type*} [NormedAddCommGroup E] (f : Point 2 → E) : Prop :=
  Integrable f volume

theorem jet_integrable (K : Set (Point 2)) [CompactSpace K] (N : ℕ)
    (hH : IsTensorTest H) (hφ : IsUnitBumpAt φ 0 δ) :
    IntegrableMap (fun t => jet K N (window_test hφ hH t)) := by
  refine Continuous.integrable_of_hasCompactSupport (E := Jet K N)
    (f := fun t => jet K N (window_test hφ hH t)) ?_ ?_
  · refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun n => ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Point 2 × K =>
      iteratedFDeriv ℝ n.val (fun y => window φ H p.1 y i j) p.2.val)
    simp_rw [window_iterated]
    exact ((hH.2.2 i j).continuous.comp continuous_fst).smul
      (((φ.smooth ⊤).continuous_iteratedFDeriv (by simp)).comp
        ((continuous_subtypeVal.comp continuous_snd).sub continuous_fst))
  refine hH.1.mono fun t ht he => ht ?_
  funext i j n
  apply ContinuousMap.ext
  intro x
  change iteratedFDeriv ℝ n.val (fun y => window φ H t y i j) x.val = 0
  rw [window_iterated,he,Matrix.zero_apply,zero_smul]

def evaluate (K : Set (Point 2)) [CompactSpace K] (N : ℕ)
    (i j : Fin 3) (n : Fin (N+1)) (x : K) :
    Jet K N →L[ℝ] (Point 2 [×n.val]→L[ℝ] ℝ) :=
  { toFun := fun J => J i j n x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (continuous_eval_const x).comp
      ((continuous_apply n).comp ((continuous_apply j).comp (continuous_apply i))) }

theorem jet_integral (K : Set (Point 2)) [CompactSpace K] (N : ℕ)
    (hH : IsTensorTest H) (hφ : IsUnitBumpAt φ 0 δ) :
    jet K N (smear_test hφ hH) = ∫ t, jet K N (window_test hφ hH t) := by
  funext i j n
  apply ContinuousMap.ext
  intro x
  change iteratedFDeriv ℝ n.val (fun y => smear φ H y i j) x.val =
    evaluate K N i j n x (∫ t, jet K N (window_test hφ hH t))
  rw [smear_iterated hH hφ]
  refine Eq.trans ?_ (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
    (E := Jet K N) (Fₗ := Point 2 [×n.val]→L[ℝ] ℝ) (evaluate K N i j n x)
    (φ := fun t => jet K N (window_test hφ hH t)) (jet_integrable K N hH hφ))
  exact integral_congr_ae (Eventually.of_forall fun t => (window_iterated φ H t x.val i j n.val).symm)

theorem Order.exchange (ho : Order L K N) (hL : Linear L) (hK : IsCompact K)
    (hH : IsTensorTest H) (hφ : IsUnitBumpAt φ 0 δ) (hsub : tsupport H + closedBall 0 δ ⊆ K) :
    Integrable (fun t => L (window φ H t)) volume ∧
      L (smear φ H) = ∫ t, L (window φ H t) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨T,hT⟩ := ho.represent hL
  have hw : (fun t => L (window φ H t)) = fun t => T (jet K N (window_test hφ hH t)) :=
    funext fun t => (hT _ _ ((window_support hφ hH.1 t).trans hsub)).symm
  simp only [hw]
  have hi := jet_integrable K N hH hφ
  unfold IntegrableMap at hi
  exact ⟨ContinuousLinearMap.integrable_comp (H := Jet K N) (E := ℝ) (σ := RingHom.id ℝ)
    (φ := fun t => jet K N (window_test hφ hH t)) T hi,by
    rw [← hT _ (smear_test hφ hH) ((smear_support hφ hH.1).trans hsub),
      jet_integral K N hH hφ]
    exact (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := Jet K N) (Fₗ := ℝ)
      T (φ := fun t => jet K N (window_test hφ hH t)) hi).symm⟩

end StressTensor.Mollifier
end
