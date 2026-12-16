module

public import UniqueCFT.Lattice.Report.Null.Atom
public import UniqueCFT.Lattice.Report.Null.Actual

/-! A reverse map between full-support report laws. Its forward
pairing uses only letters from cells outside the fine box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Instrument Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure (Site → A)} {Q : Site → (Site → A) → Law A}
    {f g : (Site → A) → ℝ} {O S : Finset Site} {a : A}

structure Transport (μ ν : Measure (Site → A)) (n : ℕ)
    (R : ((Site → A) → ℝ) → (Site → A) → ℝ) : Prop where
  continuous : ∀ f, Continuous f → Continuous (R f)
  bound : ∀ f, Continuous f → ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ y, |R f y| ≤ C
  pair : ∀ (k : ℕ) (O : Finset Site), Disjoint O (box k) →
    ∀ g, Reads O g → ∃ (T : Finset Site) (G : (Site → A) → ℝ),
      Disjoint T (box (n*k)) ∧ Reads T G ∧ ∀ f, Continuous f →
      (∫ y, g y * R f y ∂ν) = ∫ x, G x * f x ∂μ

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]


theorem Lawful.mean (h : Lawful μ Q a) (hd : Disjoint O S)
    (hg : Reads O g) (hf : Continuous f) :
    (∫ x, g x * resample Q a S f x ∂μ) = ∫ x, g x * f x ∂μ := by
  simpa only [mul_comm] using (h.exterior_integral hd hf hg).symm

end UniqueCFT.Report.Null
end
