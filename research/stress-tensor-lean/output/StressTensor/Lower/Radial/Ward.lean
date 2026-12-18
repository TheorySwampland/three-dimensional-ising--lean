module

public import StressTensor.Lower.Radial.Experiment
public import StressTensor.Ward.Balance
import StressTensor.Probe.Coarse.Width
import UniqueCFT.Lattice.Observation.CellSupport

/-! The separated Ward experiment follows from the uncalibrated affine
grid. At each sufficiently small fixed relative width the cutoff is
outside the strain support and cannot change either magnetic argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Experiment (reading)
open StressTensor.Contact (affineCut coarse physicalBox)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ ω b R δ ρ a : ℝ} {W : WightmanFamily 2} {f g : RealTest} {v : Fin 3 → RealTest}
    {H : Point 2 → Tensor} {F : Fin 2 → RealTest} {P : Tensor → Unit.Cell}

theorem clear_cut (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hP : Unit.Cell.Covariant P) (ha : 0 < a) (hd : δ ≤ ρ) (hc : Clear H F ρ) :
    affineCut ν z P H F δ a = affineCut ν z P H F 0 a := by
  unfold affineCut
  refine tsum_congr fun x => integral_congr_ae (Eventually.of_forall fun σ => ?_)
  by_cases hx : H (latticePoint a x) = 0
  · simp [hx,Contact.value_zero hP,UniqueCFT.Mixing.shiftReading]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => tsum_congr fun y => ?_)
  by_cases hy : F i (latticePoint a y) = 0
  · simp [hy]
  have hh := hd.trans_lt (hc _ (subset_tsupport _ hx) i _ (subset_tsupport _ hy))
  rw [← dist_eq_norm,UniqueCFT.Observation.site_distance ha] at hh
  have he : ⌈δ/a⌉₊ ≤ latticeRadius (y-x) :=
    Nat.ceil_le.mpr ((div_le_iff₀' ha).mpr hh.le)
  simp only [ite_eq_left he,zero_div,Nat.ceil_zero,Nat.zero_le,ite_true]

theorem cutoff_tendsto (hω : ω < 1) : Tendsto (Ward.cutoff ω) (𝓝[>] 0) (𝓝 0) := by
  have h := (Probe.Coarse.cutoff_small hω).const_mul 2
  rw [mul_zero] at h
  exact h.congr fun _ => by unfold Ward.cutoff Contact.coarseCutoff Probe.Coarse.cutoff; ring

/-- Grid comparison with no magnetic sites omitted. -/
def GridZero (ν : CriticalState) (z : ℝ → NormalizationFactor) (b ω : ℝ)
    (H : Point 2 → Tensor) (F : Fin 2 → RealTest) : Prop :=
  Ward.Vanishes (fun h a => Ward.grid ν z F b (Ward.physical H) h a -
    affineCut ν z (coarse ν ω h) H F 0 a)

theorem grid_zero (hc : Clear H F ρ) (hρ : 0 < ρ) (hω : ω < 1)
    (hs : Ward.ShearComparison ν z b ω H F) : GridZero ν z b ω H F := by
  apply Ward.Vanishes.congr hs
  filter_upwards [(cutoff_tendsto hω).eventually_le_const hρ] with h hh
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Ward.exterior,clear_cut ν z (Contact.coarse_covariant ν ω h) ha hh hc]

theorem strain_clear (hp : Pair R f g) (hv : Velocity R v) :
    Clear (Ward.project (strain v)) ![f,g] (R/2) := by
  intro x hx i y hy
  exact lt_trans (by linarith only [hp.positive])
    (hp.separated hv (Experiment.project_support _ hx) i y hy)

theorem source_cut (hc : ∀ a, 0 < a → Ward.Covers (physicalBox b a) a F)
    (hk : Ward.Cancellation ν z Δ b F v)
    (hg : GridZero ν z b ω (Ward.project (strain v)) F) :
    Ward.Vanishes (fun h a => Ward.sourceMoment ν z Δ a v F -
      affineCut ν z (coarse ν ω h) (Ward.project (strain v)) F 0 a) := by
  have hh := (((((Ward.Vanishes.add hg hk.skew).add hk.scalar).add hk.shift).add
    hk.quadratic).add hk.tail)
  refine hh.congr (Eventually.of_forall fun h => ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Ward.grid_split ν z F b Δ v h a ha (hc a ha)]
  ring

theorem mesh_limit : Tendsto Prod.snd Ward.scales (𝓝[>] (0:ℝ)) := by
  intro s hs
  change ∀ᶠ _h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ s
  exact Eventually.of_forall fun _ => hs

theorem strain_reading (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hs : OnSeparated ν z) (hω : 0 < ω) (hu : ω < 1)
    (hp : Pair R f g) (hv : Velocity R v)
    (hc : ∀ a, 0 < a → Ward.Covers (physicalBox b a) a ![f,g])
    (hk : Ward.Cancellation ν z Δ b ![f,g] v)
    (hg : GridZero ν z b ω (Ward.project (strain v)) ![f,g]) :
    reading ν z 2 (strain v) ![f,g] = Ward.response μ 0 v ![f,g] := by
  have : Ward.scales.NeBot := scales_neBot
  have hd : Experiment.Separated (strain v) ![f,g] := by
    intro x hx i y hy he
    have h := hp.separated hv hx i y hy
    rw [he,sub_self,norm_zero] at h
    exact h.not_ge (mul_pos zero_lt_two hp.positive).le
  have ht := hs _ _ (Ward.strain_test hv.compact) hp.compact hd 1 ω one_pos hω hu
  have hz := source_cut hc hk hg
  have hx := Tendsto.add hz ht
  rw [zero_add] at hx
  have he : Tendsto (fun x => Ward.sourceMoment ν z Δ x.2 v ![f,g]) Ward.scales
      (𝓝 (reading ν z 2 (strain v) ![f,g])) := by
    refine hx.congr' (eventually_curry_iff.mpr (Eventually.of_forall fun h => ?_))
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [Experiment.sweep_eq ν z _ _ ω h (show 0 < a from ha),sub_add_cancel]
  have heq := tendsto_nhds_unique he ((Ward.source_limit hl hp.compact Δ v).comp mesh_limit)
  rw [heq,hp.response hv,hp.response hv]

theorem separated_ward_zero (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hs : OnSeparated ν z) (hω : 0 < ω) (hu : ω < 1)
    (hc : ∀ {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest},
      Pair R f g → Velocity R v →
        ∃ b, (∀ a, 0 < a → Ward.Covers (physicalBox b a) a ![f,g]) ∧
          Ward.Cancellation ν z Δ b ![f,g] v ∧
          GridZero ν z b ω (Ward.project (strain v)) ![f,g]) :
    SeparatedWard μ (reading ν z) := by
  intro R f g v hp hv
  obtain ⟨b,hb,hk,hg⟩ := hc hp hv
  exact strain_reading hl hs hω hu hp hv hb hk hg

theorem separated_ward (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hs : OnSeparated ν z) (hω : 0 < ω) (hu : ω < 1)
    (hc : ∀ {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest},
      Pair R f g → Velocity R v →
        ∃ b, (∀ a, 0 < a → Ward.Covers (physicalBox b a) a ![f,g]) ∧
          Ward.Cancellation ν z Δ b ![f,g] v ∧
          Ward.ShearComparison ν z b ω (Ward.project (strain v)) ![f,g]) :
    SeparatedWard μ (reading ν z) := by
  refine separated_ward_zero (Δ := Δ) hl hs hω hu ?_
  intro R f g v hp hv
  obtain ⟨b,hb,hk,hg⟩ := hc hp hv
  exact ⟨b,hb,hk,grid_zero (strain_clear hp hv) (half_pos hp.positive) hu hg⟩

theorem separated_ward_full (hw : IsMagneticCFTLimit ν z μ W Δ)
    (hs : OnSeparated ν z) (hω : 0 < ω) (hu : ω < 1)
    (hc : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
      ∀ v : Fin 3 → RealTest, IsCompactFamily v →
        ∃ b, (∀ a, 0 < a → Ward.Covers (physicalBox b a) a f) ∧
          Ward.Cancellation ν z Δ b f v ∧
          Ward.ShearComparison ν z b ω (Ward.project (strain v)) f) :
    SeparatedWard μ (reading ν z) :=
  separated_ward (Δ := Δ) hw.1 hs hω hu fun hp hv => hc 2 _ hp.compact _ hv.compact

end StressTensor.Lower.Radial
end
