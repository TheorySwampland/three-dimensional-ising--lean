module

public import UniqueCFT.Lattice.Report.Lift.FiniteBack
public import UniqueCFT.Lattice.Report.Lift.Encoded

/-! Pair a table reading with a finite cylinder. The definition uses
a common sequence of boxes. Actual mixed convergence gives consistent
finite expectations independently of the choice of surrounding box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial MeasureTheory
open scoped Classical Topology

variable {A : Type} [Fintype A]

def indicator (O : Finset Site) (x z : Site → A) : ℝ :=
  if ∀ i ∈ O, z i = x i then 1 else 0

def average (μ : FieldLaw) (K : Kernel A) (a : A) (J : Finset Site)
    (f : (Site → A) → ℝ) :=
  ∑ z : ↥J → A, priorMass μ K a J z * f (Update.fill J a z)

def paired (μ : FieldLaw) (K : Kernel A) (a : A) (f : (Site → A) → ℝ)
    (O : Finset Site) (x : Site → A) (J : Finset Site) :=
  average μ K a J (fun z => f z * indicator O x z)

def pair (μ : FieldLaw) (K : Kernel A) (a : A) (f : (Site → A) → ℝ)
    (O : Finset Site) (x : Site → A) :=
  limUnder atTop (fun m => paired μ K a f O x (box m))

omit [Fintype A] in
theorem indicator_reads (O : Finset Site) (x : Site → A) : Reads O (indicator O x) := by
  intro z y h
  have he : (∀ i ∈ O, z i = x i) ↔ ∀ i ∈ O, y i = x i :=
    ⟨fun hz i hi => (h i hi).symm.trans (hz i hi),fun hy i hi => (h i hi).trans (hy i hi)⟩
  simp only [indicator,he]

omit [Fintype A] in
theorem indicator_le (O : Finset Site) (x z : Site → A) : |indicator O x z| ≤ 1 := by
  unfold indicator
  split <;> simp

namespace Mixed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Kernel P.menu.A}
    (h : Mixed s W μ K) (a : P.menu.A)
    {S J J' : Finset Site} {f : (Site → P.menu.A) → ℝ}

include h

theorem average_limit (J : Finset Site) (f : (Site → P.menu.A) → ℝ) :
    Tendsto (fun j => (((W j).array J).law ν.val).mean (fun z => f (Update.fill J a z)))
      atTop (𝓝 (average μ K a J f)) := by
  unfold average Law.mean
  exact tendsto_finsetSum _ fun z _ => (h.prior a J z).mul_const _

theorem average_congr (hf : Reads S f) (hj : S ⊆ J) (hj' : S ⊆ J') :
    average μ K a J f = average μ K a J' f := by
  let _ : MeasurableSpace P.menu.A := ⊤
  refine tendsto_nhds_unique ((h.average_limit a J f).congr ?_) (h.average_limit a J' f)
  intro j
  rw [←(W j).average,←(W j).average]
  apply integral_congr_ae
  filter_upwards with z
  exact hf _ _ fun i hi => by simp [Update.fill,hj hi,hj' hi]

theorem prior_total (J : Finset Site) :
    (∑ z, priorMass μ K a J z) = 1 := by
  have ht := tendsto_finsetSum (Finset.univ : Finset (↥J → P.menu.A)) (fun z _ => h.prior a J z)
  exact tendsto_nhds_unique (ht.congr fun j => (((W j).array J).law ν.val).total)
    tendsto_const_nhds

theorem prior_pos (J : Finset Site) (z : ↥J → P.menu.A) :
    0 < priorMass μ K a J z :=
  (pow_pos (half_pos P.menu.pos) _).trans_le (h.mass_lower J (Update.fill J a z))

theorem average_indicator (O : Finset Site) (x : Site → P.menu.A) (ho : O ⊆ J) :
    average μ K a J (indicator O x) = Projection.mass μ K O x := by
  rw [h.average_congr a (indicator_reads O x) ho (Finset.Subset.refl _),average]
  rw [Finset.sum_eq_single_of_mem (O.restrict x) (Finset.mem_univ _)]
  · have he (i) (hi : i ∈ O) : Update.fill O a (O.restrict x) i = x i := by
      simp [Update.fill,hi]
    rw [indicator,ite_eq_left he,mul_one,priorMass,Projection.mass,Projection.mass]
    exact integral_congr_ae (.of_forall fun X => Finset.prod_congr rfl fun i hi =>
      congrArg (Law.mass _) (he i hi))
  intro z _ hz
  have hn : ¬ ∀ i ∈ O, Update.fill O a z i = x i := by
    intro he
    apply hz
    funext i
    simpa only [Update.fill,dite_eq_left i.property,Finset.restrict] using he i.val i.property
  rw [indicator,ite_eq_right hn,mul_zero]

end Mixed
end UniqueCFT.Report.Lift
end
