module

public import StressTensor.Bump.Uniform.Limit
public import StressTensor.Bump.Exchange
import Mathlib.Analysis.Normed.Operator.Basic

/-! The integral of shrinking radial windows recovers a pointwise
limit on a single compact neighborhood. No values off that neighborhood,
or outside the originally prescribed trace convention, are required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter MeasureTheory QFTInfra.Foundation Metric QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mollifier (Jet jet jet_bound jet_sub test_sub)
open scoped Topology Pointwise

variable {K : Set (Point 2)} {tf : Bool} {S : Reading}
    {H : Window} {δ : ℝ}

/-- Extend a local reading only after the uniform-order argument. -/
theorem extend (hK : IsCompact K) (hL : LinearOn S K tf) (ho : FiniteOrder S K tf) :
    ∃ (T : Reading) (N : ℕ), Mollifier.Linear T ∧ Mollifier.Order T K N ∧
      ∀ F, Test K tf F → T F = S F := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N, C, _, hb⟩ := ho
  let A := {F : Window // Test K tf F}
  let _ : Nonempty A := ⟨⟨0, Test.zero K tf⟩⟩
  let J : A → Jet K N := fun x => jet K N x.property.smooth
  have hl (x y : A) (c : ℝ) : ∃ z : A, J z = J x - c • J y ∧
      S z.val = S x.val - c * S y.val :=
    ⟨⟨_, x.property.sub y.property c⟩, jet_sub K N x.property.smooth y.property.smooth c,
      hL _ _ x.property y.property c⟩
  have he (x : A) : |S x.val| ≤ C * ‖J x‖ :=
    hb x.val x.property _ (norm_nonneg _) (jet_bound x.property.smooth x.property.support)
  obtain ⟨U, hU⟩ := Mollifier.extend J (fun x => S x.val) hl he
  let T : Reading := fun F => if h : IsTensorTest F then U (jet K N h) else 0
  have hT (F : Window) (hF : IsTensorTest F) : T F = U (jet K N hF) := dite_eq_left hF
  refine ⟨T, N, ?_, ?_, fun F hF => (hT F hF.smooth).trans (hU ⟨F, hF⟩)⟩
  · intro F G hF hG c
    rw [hT _ (test_sub hF hG c), hT F hF, hT G hG, jet_sub, map_sub, map_smul, smul_eq_mul]
  · obtain ⟨B, hB, h⟩ := U.bound
    refine ⟨B, hB.le, fun F hF _ b h0 hj => ?_⟩
    rw [hT F hF, ← Real.norm_eq_abs]
    refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => (pi_norm_le_iff_of_nonneg h0).mpr
      fun j => (pi_norm_le_iff_of_nonneg h0).mpr fun n => (ContinuousMap.norm_le _ h0).mpr ?_
    exact fun x => hj i j n.val (Nat.le_of_lt_succ n.isLt) x.val

theorem recover_local (hK : IsCompact K) (hL : LinearOn S K tf) (ho : FiniteOrder S K tf)
    (hH : Test K tf H) (hδ : 0 < δ) (hs : tsupport H + closedBall 0 δ ⊆ K) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun t => S (tensor r t (H t))) volume) ∧
      Tendsto (fun r => ∫ t, S (tensor r t (H t))) (𝓝[>] 0) (𝓝 (S H)) := by
  obtain ⟨T, _, hl, hb, he⟩ := extend hK hL ho
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (fun t => T (tensor r t (H t))) = (fun t => S (tensor r t (H t))) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with r hr hr'
    funext t
    refine he _ ⟨tensor_test hr t (hH.smooth.2.1 t), ?_, fun ht y => ?_⟩
    · exact (window_support hr hH.smooth.1 t).trans ((Set.add_subset_add Set.Subset.rfl
        (closedBall_subset_closedBall ((half_le_self (le_of_lt hr)).trans (le_of_lt hr')))).trans hs)
    · rw [tensor, Matrix.trace_smul, hH.trace ht, smul_zero]
  constructor
  · filter_upwards [eventually_exchange hb hl hK hH.smooth hδ hs, heq] with r hr he'
    exact he' ▸ hr.1
  · rw [← he H hH]
    exact (tendsto_exchange hb hl hK hH.smooth hδ hs).congr' (heq.mono fun _ hx => by rw [hx])

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem recover_limit {L : ι → Reading} (hK : IsCompact K)
    (h : ∀ᶠ i in l, LinearOn (L i) K tf ∧ FiniteOrder (L i) K tf)
    (ht : ∀ F, Test K tf F → Tendsto (fun i => L i F) l (𝓝 (S F)))
    (hH : Test K tf H) (hδ : 0 < δ) (hs : tsupport H + closedBall 0 δ ⊆ K) :
    Tendsto (fun r => ∫ t, S (tensor r t (H t))) (𝓝[>] 0) (𝓝 (S H)) := by
  obtain ⟨hl, ho⟩ := regular_limit hK h ht
  exact (recover_local hK hl ho hH hδ hs).2

theorem lattice_recover {m : ℕ} (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ι → ℝ × ℝ) (a : ι → ℝ) (f : ι → Fin m → RealTest) (hK : IsCompact K)
    (h : ∀ᶠ i in l, 0 < a i ∧ IsCompactFamily (f i))
    (ht : ∀ F, Test K tf F →
      Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) F (f i)) l (𝓝 (S F)))
    (hH : Test K tf H) (hδ : 0 < δ) (hs : tsupport H + closedBall 0 δ ⊆ K) :
    Tendsto (fun r => ∫ t, S (tensor r t (H t))) (𝓝[>] 0) (𝓝 (S H)) := by
  refine recover_limit (L := fun i F => smearedMoment ν z (ℓ i) (a i) F (f i))
    hK ?_ ht hH hδ hs
  filter_upwards [h] with i hi
  obtain ⟨hl, C, hC, hb⟩ := lattice_regular ν z (ℓ i) hK hi.1 hi.2
  exact ⟨fun F G hF hG => hl F G hF.smooth hG.smooth hF.support hG.support,
    0, C, hC, fun F hF => hb F hF.smooth hF.support⟩

end StressTensor.Bump.Uniform
end
