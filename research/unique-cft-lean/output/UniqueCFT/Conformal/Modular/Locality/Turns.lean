module

public import UniqueCFT.Conformal.Modular.Locality.RotateGerm

/-! After the change of time direction, the observation and the
left test form one square-integrable future vector. The reading and
the right test form another. Neither depends on the displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Entropy Entropy.Planar Entropy.Kosaki Coupling
open StripWindow.Interior StripWindow.Interior.Bilateral
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

open UniqueCFT.Transfer (proxyBall)

section Pullback

variable {X : Type*} {U V : MeasurableSpace X} [M : MeasurableSpace X] {ρ : Measure X}
    {Y : Type*} [NormedAddCommGroup Y] {g : X → Y} {u : X → X}

private theorem localized (hp : MeasurePreserving u ρ ρ)
    (hl : Measurable[U,V] u) (hg : AEStronglyMeasurable[V] g ρ) :
    AEStronglyMeasurable[U] (g ∘ u) ρ :=
  ⟨hg.mk g ∘ u,hg.stronglyMeasurable_mk.comp_measurable hl,
    hp.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk⟩

private theorem vector_product {f g : X → ℂ} (hu : U ≤ M)
    (hf : AEStronglyMeasurable[U] f ρ) (hg : AEStronglyMeasurable[U] g ρ)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂ρ, ‖f x‖ ≤ C) (hi : MemLp g 2 ρ) :
    ∃ v ∈ lpMeas ℂ ℂ U 2 ρ, v =ᵐ[ρ] fun x => f x * g x := by
  obtain ⟨C,hC⟩ := hb
  have hfg : MemLp (fun x => f x * g x) 2 ρ := by
    refine hi.of_le_mul (c := C) ((hf.mul hg).mono hu) ?_
    filter_upwards [hC] with x h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨_,?_,hfg.coeFn_toLp⟩
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ((hf.mul hg).congr hfg.coeFn_toLp.symm)

end Pullback

abbrev leftEdge (e : Circle) (o : ℂ) (r : ℝ) := height e o + 13*r
abbrev rightEdge (e : Circle) (b : ℂ) (r : ℝ) := height e b - 2*r

def leftWord (e : Circle) (α h : ℝ) (x w : Lp ℂ 2 μ.toMeasure) (ω : TemperedField) : ℂ :=
  x (tick h (leftTurn e α ω)) * conj (w (leftTurn e α ω))

def rightWord (e : Circle) (β h : ℝ) (y : Lp ℂ 2 μ.toMeasure)
    (m : TemperedField → ℝ) (ω : TemperedField) : ℂ :=
  (m (rightTurn e β ω) : ℂ) * y (tick (-h) (rightTurn e β ω))

variable (e : Circle) (o b : ℂ) {r : ℝ} (hr : 0 < r) (h : ℝ)
    {x y w : Lp ℂ 2 μ.toMeasure} {m : TemperedField → ℝ}

include hμ hr in
theorem left_word (hx : x ∈ lpMeas ℂ ℂ
    (localGerm {z | -(leftEdge e o r - r) < height (-e) z}) 2 μ.toMeasure)
    (hb : bounded x) (hw : w ∈ lpMeas ℂ ℂ (localField (proxyBall o r)) 2 μ.toMeasure) :
    ∃ v ∈ future μ, v =ᵐ[μ.toMeasure] leftWord e (leftEdge e o r) h x w := by
  have hl := leftTurn_preserving hμ e (leftEdge e o r)
  have hp := (tick_preserving hμ h).comp hl
  have hh := localized hp (leftTurn_germ e (leftEdge e o r) hr h)
    (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
  have hg := localized hl (leftTurn_proxy e o hr) (mem_lpMeas_iff_aestronglyMeasurable.mp hw)
  have hi := (Lp.memLp w).comp_measurePreserving hl
  refine vector_product (localField_le _) hh
    (Complex.continuous_conj.comp_aestronglyMeasurable hg) ?_ ?_
  · obtain ⟨C,hC⟩ := hb
    exact ⟨C,hp.quasiMeasurePreserving.ae hC⟩
  · refine hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
    exact .of_forall fun _ => (Complex.norm_conj _).le

include hμ hr in
theorem right_word (hy : y ∈ lpMeas ℂ ℂ
    (localGerm {z | rightEdge e b r + r < height e z}) 2 μ.toMeasure)
    (hm : RecordBound μ.toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm (Metric.ball b r)] m μ.toMeasure) :
    ∃ v ∈ future μ, v =ᵐ[μ.toMeasure] rightWord e (rightEdge e b r) h y m := by
  have ht := rightTurn_preserving hμ e (rightEdge e b r)
  have hp := (tick_preserving hμ (-h)).comp ht
  have hh := localized hp (rightTurn_germ e (rightEdge e b r) hr (-h))
    (mem_lpMeas_iff_aestronglyMeasurable.mp hy)
  have hg := localized ht (rightTurn_ball e b hr) hl
  refine vector_product (localField_le _)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg) hh ?_
    ((Lp.memLp y).comp_measurePreserving hp)
  obtain ⟨C,hC⟩ := hm.bound
  refine ⟨C,?_⟩
  filter_upwards [ht.quasiMeasurePreserving.ae hC] with ω hω
  simpa only [Function.comp_apply, Complex.norm_real,Real.norm_eq_abs] using hω

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
