module

public import UniqueCFT.Entropy.StateReference
public import UniqueCFT.Lattice.Strip.Window.ScalarLimit

/-!
# Transport of the conditional density identity

Recovery of window and exterior tests combines with convergence of
the ring predictor and bounded convergence in measure of the reciprocal
likelihood. The limiting field can live on a different probability
space from the lattice via a measure-preserving sample.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Kosaki Filter MeasureTheory StripWindow
open scoped Topology

variable {α β : Type*} [MeasurableSpace α] {V O R : MeasurableSpace β}
    [m₀ : MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {X : α → β} (hX : MeasurePreserving X μ ν)
    {d : ℕ → α → ℝ} {q : β → ℝ}

include hX in
theorem coupled_mem_of_closed {D : Set ℝ} (hD : IsClosed D)
    (hq : AEStronglyMeasurable q ν)
    (hd : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, d n ω ∈ D)
    (ht : TendstoInMeasure μ d atTop (q ∘ X)) :
    ∀ᵐ z ∂ν, q z ∈ D := by
  obtain ⟨φ,hφ,h⟩ := ht.exists_seq_tendsto_ae
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  have h' : ∀ᵐ ω ∂μ, ∀ n : ℕ, N ≤ n → d n ω ∈ D := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ hω _ => hω
    exact Eventually.of_forall fun _ hn' => (hn hn').elim
  let f := hq.mk q
  have hf : ∀ᵐ z ∂ν, f z ∈ D := by
    rw [← hX.map_eq, ae_map_iff hX.measurable.aemeasurable
      (show MeasurableSet {z | f z ∈ D} from
        hq.stronglyMeasurable_mk.measurable hD.measurableSet)]
    filter_upwards [h,h',hX.quasiMeasurePreserving.ae_eq_comp hq.ae_eq_mk] with ω hω hw he
    change q (X ω) = f (X ω) at he
    rw [← he]
    exact hD.mem_of_tendsto hω (hφ.tendsto_atTop.eventually (eventually_atTop.mpr ⟨N, hw⟩))
  filter_upwards [hf,hq.ae_eq_mk] with z hz he
  rwa [he]

variable [IsFiniteMeasure ν]
    [Fact (R ≤ m₀)]
    {P A B : ℕ → Submodule ℝ (Lp ℝ 2 μ)}
    [∀ n, (P n).HasOrthogonalProjection] [∀ n, (A n).HasOrthogonalProjection]
    [∀ n, (B n).HasOrthogonalProjection]

/-- Pullback is the isometry used in both germ recovery and convergence. -/
abbrev sampleMap : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ X hX

theorem reference_of_germs (hv : V ≤ m₀) (ho : O ≤ m₀) (hr : R ≤ O)
    (hV : GermRecovery (sampleMap hX) (lpMeas ℝ ℝ V 2 ν) P)
    (hO : GermRecovery (sampleMap hX) (lpMeas ℝ ℝ O 2 ν) A)
    (hR : GermLimit (sampleMap hX) (lpMeas ℝ ℝ R 2 ν) B)
    (hd : ∀ n, AEStronglyMeasurable (d n) μ) (hq : AEStronglyMeasurable q ν)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, |d n ω| ≤ K)
    (ht : TendstoInMeasure μ d atTop (q ∘ X))
    (he : ∀ n, ∀ u ∈ P n, ∃ v : Lp ℝ 2 μ,
      (v =ᵐ[μ] fun ω => d n ω * u ω) ∧ (A n).starProjection v = (B n).starProjection u) :
    Reference ν V O R q := by
  let : Fact (O ≤ m₀) := ⟨ho⟩
  have hq' : ∀ᵐ z ∂ν, |q z| ≤ K :=
    coupled_mem_of_closed hX (D := {r | |r| ≤ K})
      (isClosed_le continuous_abs continuous_const) hq hb ht
  apply reference_of_projection hv ho hr
  intro g hm hbound hg
  obtain ⟨C,hC⟩ := hbound
  have hf : MemLp (fun z => g z * q z) 2 ν := by
    apply MemLp.of_bound ((hm.mono hv).mul hq) (C * K)
    filter_upwards [hC,hq'] with z hz hz'
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul hz hz' (abs_nonneg _) ((abs_nonneg _).trans hz)
  refine ⟨hf, ?_⟩
  let x := hg.toLp g
  let y := hf.toLp _
  let J := sampleMap hX
  let u n := (P n).starProjection (J x)
  have hx : x ∈ lpMeas ℝ ℝ V 2 ν :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hm.congr hg.coeFn_toLp.symm)
  have hu : Tendsto u atTop (𝓝 (J x)) := hV x hx
  choose v hw hp using fun n => he n (u n) ((P n).starProjection_apply_mem _)
  have hy : J y =ᵐ[μ] fun ω => (q ∘ X) ω * J x ω := by
    have h₁ := (Lp.coeFn_compMeasurePreserving y hX).trans
      (hX.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
    have h₂ := (Lp.coeFn_compMeasurePreserving x hX).trans
      (hX.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    exact h₁.trans (h₂.mono fun _ h => (mul_comm _ _).trans (congrArg (_ * ·) h.symm))
  have hlim := l2_mul_of_measure hK hd hb hu hw ht hy
  have hro : lpMeas ℝ ℝ R 2 ν ≤ lpMeas ℝ ℝ O 2 ν := by
    intro a ha
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp ha).mono hr)
  exact projection_of_moving_identity hro hO hR hu hlim (Eventually.of_forall hp)

end UniqueCFT.Entropy.Planar
end
