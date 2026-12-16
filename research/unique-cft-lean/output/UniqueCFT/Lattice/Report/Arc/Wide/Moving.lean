module

public import UniqueCFT.Lattice.Report.Arc.Cells
public import UniqueCFT.Lattice.Report.Arc.OddPanel
import Mathlib.Analysis.Normed.Group.Tannery
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Reindexing a truncated fine sum and passing to a full lattice
series. The central term may converge without a spatial estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

def Converges (f : Site → ℝ) (u : ℕ → ℝ) :=
  ∃ c, HasSum f c ∧ Tendsto u atTop (𝓝 c)

variable {f g : Site → ℝ} {u v : ℕ → ℝ}

theorem Converges.add (hf : Converges f u) (hg : Converges g v) :
    Converges (fun i => f i + g i) (fun j => u j + v j) := by
  obtain ⟨_,hs,ht⟩ := hf
  obtain ⟨_,hs',ht'⟩ := hg
  exact ⟨_,hs.add hs',ht.add ht'⟩

theorem Converges.sub (hf : Converges f u) (hg : Converges g v) :
    Converges (fun i => f i - g i) (fun j => u j - v j) := by
  obtain ⟨_,hs,ht⟩ := hf
  obtain ⟨_,hs',ht'⟩ := hg
  exact ⟨_,hs.sub hs',ht.sub ht'⟩

theorem Converges.sum {ι : Type*} {F : ι → Site → ℝ} {U : ι → ℕ → ℝ}
    (S : Finset ι) (h : ∀ i ∈ S, Converges (F i) (U i)) :
    Converges (fun z => ∑ i ∈ S, F i z) (fun j => ∑ i ∈ S, U i j) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨_,hasSum_zero,tendsto_const_nhds⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem moving {F : ℕ → Site → ℝ} (S : ℕ → Finset Site)
    (ht : ∀ i, ∀ᶠ j in atTop, i ∈ S j)
    (h : ∀ i, Tendsto (fun j => F j i) atTop (𝓝 (f i)))
    {b : Site → ℝ} (hb : Summable b)
    (hm : ∀ j i, i ∈ S j → i ≠ 0 → |F j i| ≤ b i) :
    Converges f (fun j => ∑ i ∈ S j, F j i) := by
  let G (j : ℕ) (i : Site) := if i ∈ S j then F j i else 0
  have hg (i) : Tendsto (fun j => G j i) atTop (𝓝 (f i)) :=
    (h i).congr' ((ht i).mono fun _ hj => (ite_eq_left hj).symm)
  obtain ⟨D,hD⟩ := (h 0).abs.bddAbove_range
  let B (i : Site) := |b i| + if i = 0 then |D| else 0
  have hs : Summable B := hb.abs.add (summable_of_ne_finset_zero (s := {0})
    (fun i hi => ite_eq_right (by simpa only [Finset.mem_singleton] using hi)))
  have hB (j : ℕ) (i : Site) : ‖G j i‖ ≤ B i := by
    rw [Real.norm_eq_abs]
    by_cases hi : i ∈ S j
    · simp only [G,ite_eq_left hi]
      by_cases he : i = 0
      · simp only [he,B,ite_true]
        exact (hD (Set.mem_range_self j)).trans
          ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      simp only [B,ite_eq_right he,add_zero]
      exact (hm j i hi he).trans (le_abs_self _)
    simp only [G,ite_eq_right hi,abs_zero,B]
    split <;> positivity
  have hf := Summable.of_norm_bounded (f := f) hs fun i =>
    le_of_tendsto (hg i).norm (.of_forall fun j => hB j i)
  refine ⟨_,hf.hasSum,(tendsto_tsum_of_dominated_convergence hs hg (.of_forall hB)).congr ?_⟩
  intro j
  rw [tsum_eq_sum (s := S j) (fun i hi => ite_eq_right hi)]
  exact Finset.sum_congr rfl fun _ hi => ite_eq_left hi

def centers (n j : ℕ) (s : Site) :=
  (box (j+2)).filter fun i => n • i + s ∈ box (n*(j+2))

variable {n : ℕ}

theorem centers_cover (ho : Odd n) (s : Site) (hs : s ∈ Seam.cell n 0) (i : Site) :
    ∀ᶠ j in atTop, i ∈ centers n j s := by
  have hn := ho.pos
  filter_upwards [eventually_ge_atTop (latticeRadius (n • i + s))] with j hj
  have he : n • i + s ∈ box (n*(j+2)) :=
    mem_box_iff_latticeRadius_le.mpr (hj.trans ((Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_left _ hn)))
  refine Finset.mem_filter.mpr ⟨?_,he⟩
  by_contra hm
  exact Posterior.cell_out ho (shifted_cell.mpr hs) hm
    (Resampling.included (Nat.le_add_right _ _) he)

theorem disassemble (ho : Odd n) (j : ℕ) (f : Site → ℝ) :
    (∑ s ∈ Seam.cell n 0, ∑ i ∈ centers n j s, f (n • i+s)) =
      ∑ i ∈ box (n*(j+2)), f i := by
  rw [Finset.sum_sigma' (σ := fun _ : Site => Site)]
  refine Finset.sum_bij (fun p _ => n • p.2+p.1) ?_ ?_ ?_ ?_
  · exact fun p hp => (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
  · rintro ⟨s,z⟩ hz ⟨u,t⟩ ht he
    have hs : n • z+s ∈ Seam.cell n z := shifted_cell.mpr (Finset.mem_sigma.mp hz).1
    have hu : n • t+u ∈ Seam.cell n t := shifted_cell.mpr (Finset.mem_sigma.mp ht).1
    change n • z+s = n • t+u at he
    rw [he] at hs
    obtain rfl := Seam.cell_unique hs hu
    obtain rfl := add_left_cancel he
    rfl
  · intro x hx
    obtain ⟨z,hz⟩ := Seam.exists_cell ho.pos x
    refine ⟨⟨x-n • z,z⟩,Finset.mem_sigma.mpr ⟨to_center hz,Finset.mem_filter.mpr ⟨?_,?_⟩⟩,
      add_sub_cancel _ _⟩
    · by_contra hm
      exact Posterior.cell_out ho hz hm (Resampling.included (Nat.le_add_right _ _) hx)
    simpa only [add_sub_cancel] using hx
  · exact fun _ _ => rfl

end UniqueCFT.Report.Arc.Wide
end
