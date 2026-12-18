module

public import StressTensor.Joint.Spin.Projection
public import StressTensor.Kernel.Transfer
import StressTensor.Sampling

/-! A point magnetic representative outside a cube. Each narrow probe
works for every realization and every moving representative. Comparing two
probes along one realization makes the limiting vector independent of it. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {η μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {ρ ε Δ : ℝ} {R : WightmanFamily 2} {o : ℕ → Site} {x : Point 2}

def MagneticAt (ν : CriticalState) (p : NormalizationTest) (η : FieldLaw)
    (z : ℝ → NormalizationFactor) (x : Point 2) (ρ : ℝ) (v : Lp ℝ 2 η.toMeasure) : Prop :=
  ∀ {a : ℕ → ℝ} (w : Realization ν p a η) (o : ℕ → Site),
    Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) →
    Tendsto (fun j => pull w j ρ (magnetic_local z (a j) (o j))) atTop (𝓝 (bulkMap η v))

/-- A reference realization is used only for uniqueness and completeness. -/
theorem reference (hl : IsFullScalingLimit ν p η) (x : Point 2) :
    ∃ (a : ℕ → ℝ) (_ : Realization ν p a η) (o : ℕ → Site),
      Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨s, _, ⟨w⟩⟩ := exists_realization (ν := ν)
    (hl.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩)
  have ht := sample_tendsto (x := ![x]) (p := sample ![x]) (fun _ ha => nearest _ ha) 0
  refine ⟨a ∘ s, w, fun j => sample ![x] ((a ∘ s) j) 0, ?_⟩
  exact ht.comp (tendsto_nhdsWithin_iff.mpr ⟨w.limit.1.2, Eventually.of_forall w.limit.1.1⟩)

def Cubes (ν : CriticalState) (p : NormalizationTest) (η : FieldLaw) : Prop :=
  ∀ {a : ℕ → ℝ} (w : Realization ν p a η), Kernel.Cubic w

theorem approximate_magnetic (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hg : Cubes ν p η)
    (x : Point 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ v ∈ space η {y | ρ < dist y x}, ∀ {a : ℕ → ℝ} (w : Realization ν p a η)
      (o : ℕ → Site), Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) →
      ∀ᶠ j in atTop, dist (pull w j ρ (magnetic_local z (a j) (o j))) (bulkMap η v) < ε := by
  obtain ⟨f,hf,_,_,_,hfam⟩ := magnetic_average_exterior h x hρ (half_pos hε)
  obtain ⟨_,w₀,_,_⟩ := reference (ν := ν) hl x
  obtain ⟨_,b,_,hb,_⟩ := physical_limit w₀ h.1.1 h.2.1.nonzero hf
  let P := space η {y | ρ < dist y x}
  refine ⟨P.starProjection b, P.starProjection_apply_mem b, ?_⟩
  intro a w o ho
  obtain ⟨u,v,hu,hv,ht⟩ := physical_limit w h.1.1 h.2.1.nonzero hf
  have he : v = b := Lp.ext (hv.trans hb.symm)
  subst v
  have hp := (hg w).outside ho hρ (u := u) (x := b) ht
  filter_upwards [hu, hfam w.limit.1 o ho, Metric.tendsto_nhds.mp hp _ (half_pos hε)]
    with j hj hbound hnear
  have hclose := pull_close (o := o) (ρ := ρ) w hj (half_pos hε).le
    (fun H hH => hbound _ H hH (fun _ hi => (Kernel.mem_outer.mp hi).2.le))
  exact (dist_triangle _ _ _).trans_lt (lt_of_lt_of_eq
    (add_lt_add_of_le_of_lt hclose hnear) (add_halves ε))

/-- Strong L² convergence at a point, with a common vector for every
magnetic realization in the variance unit and all approaching sites. -/
theorem magnetic_at (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hg : Cubes ν p η)
    (x : Point 2) (hρ : 0 < ρ) :
    ∃ v ∈ space η {y | ρ < dist y x}, MagneticAt ν p η z x ρ v := by
  obtain ⟨d,hd,hp,h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v hv hl' using fun n => approximate_magnetic h hl hg x hρ (hp n)
  obtain ⟨_,w₀,o₀,ht⟩ := reference (ν := ν) hl x
  have hc : CauchySeq v := by
    refine cauchySeq_of_le_tendsto_0' (fun n => d n + d n) ?_ ?_
    · intro i j hij
      obtain ⟨n, hi, hj⟩ := ((hl' i w₀ o₀ ht).and (hl' j w₀ o₀ ht)).exists
      rw [← (bulkMap η).dist_map]
      exact (dist_triangle_left _ _ _).trans (add_le_add hi.le (hj.le.trans (hd.antitone hij)))
    · simpa only [add_zero] using h0.add h0
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  have hm : b ∈ space η {y | ρ < dist y x} :=
    (UniqueCFT.Radial.closed_localSpace η {y | ρ < dist y x}).mem_of_tendsto hb (Eventually.of_forall hv)
  refine ⟨b, hm, ?_⟩
  intro a w o ho
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn, hn'⟩ := ((h0.eventually_lt_const (half_pos hε)).and
    (Metric.tendsto_nhds.mp hb _ (half_pos hε))).exists
  filter_upwards [hl' n w o ho] with j hj
  have he := (bulkMap η).dist_map (v n) b
  exact (dist_triangle _ _ _).trans_lt (lt_of_lt_of_eq
    (add_lt_add (hj.trans hn) (he.trans_lt hn')) (add_halves ε))

end StressTensor.Joint
end
