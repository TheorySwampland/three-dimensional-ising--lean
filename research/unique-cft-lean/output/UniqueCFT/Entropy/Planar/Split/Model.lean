module

public import UniqueCFT.Entropy.Planar.Split.Scalar
public import UniqueCFT.Entropy.Planar.Split.Joint
public import UniqueCFT.Entropy.Planar.Support

/-! The intermediate-factor argument on the original L² space.
It needs matrix units only for the annulus. For the inner window
one uses its update and its full family of scalar readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter PulseWord.Algebra TopologicalSpace

variable {α : Type*} {m n n' v v' E Z K : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsProbabilityMeasure μ] {q p r : α → ℝ}
    (a : Correction m n μ q) (b : Correction m n' μ p) (d : Correction m Z μ r)
    {A T : VonNeumannAlgebra (Space m μ)}

theorem rows (ha : Reference μ v n E q) (hen : E ≤ n) (hev : E ≤ v)
    (hab : Apart (a.stage v) (b.stage v'))
    (u : CountableUnits (b.stage v')) (hu : u.e 0 0 = b.op)
    (hd : Reference μ E Z ⊥ r) (hi : a.op * d.op = d.op) (hj : b.op * d.op = d.op) :
    SplitRows (readings m v μ) a.op d.op u where
  p := a.starProjection
  q := d.starProjection
  sub := hi
  sub' := hu.symm ▸ hj
  one := readings_one
  adj := readings_selfAdjoint
  mul := readings_mul
  central i j := VonNeumannAlgebra.mem_commutant_iff.mp (hab a.mem_stage) _ (u.mem i j)
  separate i j _ hx :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hab (a.reading_mem hx)) _ (u.mem i j)
  compress := by
    rintro _ ⟨_,hf,hfv,rfl⟩
    let g := (hf.cond E).mono (hen.trans a.sub)
    exact ⟨_,⟨_,g,(hf.cond E).measurable.mono hev,rfl⟩,
      a.commutes_reading g ((hf.cond E).measurable.mono hen), a.compress ha hen hf hfv⟩
  scalar := a.scalar_window d ha hen hd hi

theorem split_of_projection [SeparableSpace (Space m μ)]
    (ha : Reference μ v n E q) (hen : E ≤ n) (hev : E ≤ v)
    (hv : v ≤ m) (hjoin : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v ⊔ n) 2 μ)
    (hres : Reserve a.op (a.stage v))
    (hab : Apart (a.stage v) (b.stage v'))
    (u : CountableUnits (b.stage v')) (hu : u.e 0 0 = b.op)
    (hk : K ≤ m) (hz : Z ≤ K) (he : E ≤ K)
    (hj' : JointEvents μ K Z E)
    (hint : ∀ {f : α → ℂ}, Integrable f μ → AEStronglyMeasurable[n] f μ →
      AEStronglyMeasurable[n'] f μ → AEStronglyMeasurable[K] f μ)
    (hd : Reference μ E Z ⊥ r) (hi : a.op * d.op = d.op) (hj : b.op * d.op = d.op)
    (hA : A ≤ a.stage v) (hB : a.stage v ≤ T) (hC : b.stage v' ≤ T) (hD : d.op ∈ T) :
    Nonempty (TypeI.Split A T) := by
  have h := a.rows b d ha hen hev hab u hu hd hi hj
  refine h.split hA hB hC hD hres (fun _ => a.annihilator hv hjoin) ?_
  intro x hx
  rw [hu]
  have hc : Commute a.op b.op :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hab.symm b.mem_stage) _ a.mem_stage
  exact a.joint_annihilator b d hc hi hj hk hz he hev hj' hint x hx

end UniqueCFT.Entropy.Planar.Correction
end
