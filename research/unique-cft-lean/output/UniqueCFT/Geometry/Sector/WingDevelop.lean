module

public import UniqueCFT.Geometry.Sector.Wing
public import UniqueCFT.Geometry.Pulse.SliceCausal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Causal developments of the two open wings on a common strict slice.
Membership in a projected wing uses only the last two null coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set Filter

def domain (R : ℝ) (F : Profile) : Set Point :=
  {p | |p.2.2| < R ∧ (R+p.2.2)*F (-p.2.1/(R+p.2.2)) < 2*R}

def side (R : ℝ) (F : Profile) (i : Bool) : Set Point :=
  domain R F ∩ {p | width R p.2.2 < orient i p.2.1}

def dev (f : Slice) (U : Set Point) : Set Point :=
  {p | ∀ q ∈ f.graph, ¬spacelike p q → q ∈ U}

variable {R k : ℝ} {F G : Profile} {p q : Point} {f : Slice} {U : Set Point}

theorem open_domain (R : ℝ) (h : Continuous F) : IsOpen (domain R F) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc : Continuous (fun q : Point => R + q.2.2) := by fun_prop
  have hn : 0 < R + p.2.2 := by linarith only [(abs_lt.mp hp.1).1]
  have hy : ContinuousAt (fun q : Point => -q.2.1 / (R + q.2.2)) p :=
    (show Continuous (fun q : Point => -q.2.1) by fun_prop).continuousAt.div
      hc.continuousAt hn.ne'
  exact Filter.inter_mem ((isOpen_lt (show Continuous (fun q : Point => |q.2.2|) by fun_prop)
    continuous_const).mem_nhds hp.1) ((hc.continuousAt.mul
      (h.continuousAt.comp hy)).eventually_lt continuousAt_const hp.2)

theorem open_side (R : ℝ) (h : Continuous F) (i : Bool) : IsOpen (side R F i) :=
  (open_domain R h).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem open_dev (f : Slice) (ho : IsOpen U) : IsOpen (dev f U) := f.open_causal ho

theorem mem_dev (hp : p ∈ f.graph) (hu : p ∈ U) : p ∈ dev f U := f.graph_mem_causal hp hu

theorem causal_dev (hp : p ∈ dev f U) (hq : q ∈ f.graph) (hc : ¬spacelike p q) :
    q ∈ dev f U := mem_dev hq (hp _ hq hc)

theorem dev_mono (f : Slice) {V : Set Point} (h : U ⊆ V) : dev f U ⊆ dev f V :=
  fun _ hp q hq hn => h (hp q hq hn)

theorem domain_anti (R : ℝ) (h : F ≤ G) : domain R G ⊆ domain R F := by
  intro p hp
  have hn : 0 < R + p.2.2 := by linarith only [(abs_lt.mp hp.1).1]
  exact ⟨hp.1,(mul_le_mul_of_nonneg_left (h _) hn.le).trans_lt hp.2⟩

theorem graph_of_le (h : f.graph ∩ domain R F ⊆ patch R k F) (hle : F ≤ G) :
    f.graph ∩ domain R G ⊆ patch R k G :=
  fun _ hp => ⟨(h ⟨hp.1, domain_anti R hle hp.2⟩).1,hp.2⟩

theorem graph_side (h : f.graph ∩ domain R F ⊆ patch R k F) (i : Bool) :
    f.graph ∩ side R F i ⊆ wing R k F i :=
  fun _ hp => ⟨h ⟨hp.1,hp.2.1⟩,hp.2.2⟩

theorem domain_roof (hu : |p.2.2| < R) :
    p ∈ domain R unitRoof ↔ |p.2.1| < width R p.2.2 := by
  have hn : 0 < R + p.2.2 := by linarith only [(abs_lt.mp hu).1]
  change (|p.2.2| < R ∧ (R+p.2.2)*unitRoof (-p.2.1/(R+p.2.2)) < 2*R) ↔ _
  rw [and_iff_right hu, width, Real.lt_sqrt (abs_nonneg _), sq_abs]
  simp only [unitRoof,parabola,sub_zero,one_mul]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem side_roof (R : ℝ) (i : Bool) : side R unitRoof i = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro p ⟨h,h'⟩
  have hx := (domain_roof h.1).mp h
  have ht : orient i p.2.1 ≤ |p.2.1| := by
    cases i
    · exact neg_le_abs _
    exact le_abs_self _
  exact (h'.trans_le ht).not_ge hx.le

theorem side_pair_true (R : ℝ) (F G : Profile) : side R (pair F G) true = side R F true := by
  ext p
  by_cases hu : |p.2.2| < R
  · by_cases hx : width R p.2.2 < p.2.1
    · have hn : 0 < R + p.2.2 := by linarith only [(abs_lt.mp hu).1]
      have h : -p.2.1 / (R + p.2.2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ((Real.sqrt_nonneg _).trans hx.le)) hn.le
      simp only [side,domain,pair,mem_inter_iff,mem_ofPred_eq,ite_eq_left h]
    simp [side,hx]
  simp [side,domain,hu]

theorem side_pair_false (R : ℝ) (F G : Profile) : side R (pair F G) false = side R G false := by
  ext p
  by_cases hu : |p.2.2| < R
  · by_cases hx : width R p.2.2 < -p.2.1
    · have hn : 0 < R + p.2.2 := by linarith only [(abs_lt.mp hu).1]
      have h : 0 < -p.2.1 / (R + p.2.2) := div_pos ((Real.sqrt_nonneg _).trans_lt hx) hn
      simp only [side,domain,pair,mem_inter_iff,mem_ofPred_eq,ite_eq_right h.not_ge]
    simp [side,hx]
  simp [side,domain,hu]

theorem le_pair_left (h : Fits 1 1 0 F) : F ≤ pair F unitRoof := by
  intro y
  unfold pair
  split
  · exact le_rfl
  exact h.upper _

theorem le_pair_right (h : Fits 1 1 0 F) : F ≤ pair unitRoof F := by
  intro y
  unfold pair
  split
  · exact h.upper _
  exact le_rfl

end UniqueCFT.Geometry.Sector.Wing
end
