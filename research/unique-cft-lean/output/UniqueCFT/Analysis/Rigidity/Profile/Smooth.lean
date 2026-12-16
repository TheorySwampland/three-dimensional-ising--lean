module

public import UniqueCFT.Analysis.Rigidity.Profile.Regular
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Every order of the limiting derivative tower is smooth.
All spatial hypotheses are local to the physical open set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Metric Set
open scoped Topology ContDiff

variable {ι V : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℕ} {x : Point ι} {g : Data ι V} {U : Set (Point ι)}

theorem Regular.smooth (h : Regular b g U) (hu : IsOpen U) (l : List ι) :
    ContDiffOn ℝ ∞ (field b g l) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing l with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (h.continuous hx l).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu.uniqueDiffOn]
    refine ⟨by simp,fun x => gradient (fun i => field b g (i::l) x),?_,
      fun x hx => (h.hasFDeriv hx l).hasFDerivWithinAt⟩
    exact ContDiffOn.sum (f := fun i x => coordinate i (field b g (i::l) x))
      fun i _ => (coordinate (V := V) i).contDiff.comp_contDiffOn (ih (i::l))

omit [Fintype ι] in
theorem Regular.converges (h : Regular b g U) (hx : x ∈ U) :
    Tendsto (fun n => read b g n x) atTop (𝓝 (field b g [] x)) := by
  simpa only [read,row,scaled,diff,List.length_nil,pow_zero,one_pow,one_smul]
    using h.tendsto hx []

def localMesh (hb : 2 ≤ b) (x : Point ι) (r : ℝ) :=
  mesh hb (Subtype.val : ball x r → Point ι)

variable [CompleteSpace V]

theorem regular_of_tables (hb : 2 ≤ b)
    (hh : ∀ x ∈ U, ∀ q : ℕ, ∃ r : ℝ, 0 < r ∧
      let t := localMesh hb x r
      let f : Table ι (ball x r) V := fun _ => g
      Initial t f ∧ Decay t (rate b q) (defect b f) ∧
      ∃ p : ℕ, ∀ i, Decay t (rate b q) (delta (List.replicate p i) f)) :
    Regular b g U := by
  refine ⟨hb,?_⟩
  intro x hx l
  obtain ⟨r,hr,h₀,he,p,hp⟩ := hh x hx l.length
  obtain ⟨C,hC,hu⟩ := jet_limit (h₀.further l) he hp
  refine ⟨C,hC,?_⟩
  filter_upwards [ball_mem_nhds x hr] with z hz
  exact hu ⟨z,hz⟩

end UniqueCFT.Rigidity.Profile
end
