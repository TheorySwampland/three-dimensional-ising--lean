module

public import IsingI.Wire.Disclosure
public import IsingI.Wire.GKS

/-! Bound a folded hit by the ratio of odd and even double insertions.
Only the unhit blocks need Griffiths comparison. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (M : FoldedGraph V E) {H W : Finset V} {p q : Source V}

/-- All blocks together give the partition function on the symmetric double. -/
theorem total_eq (hh : H ⊆ M.side) (hp : SupportedIn p H) (hq : SupportedIn q H) :
    M.full.Z (M.both H H) (p + q ∘ M.flip) =
      ∑ S ∈ (H ∪ M.plane).powerset with M.plane ⊆ S,
        block M.half M.plane (H ∪ M.plane) S p q := by
  rw [FoldedGraph.both, M.join H hh H hh p q hp hq, ← M.half.fold_const_one]
  simpa only [mul_one] using fold_disclose M.half
    (P := M.plane) (D := H ∪ M.plane) Finset.subset_union_right p q (fun _ => 1)

theorem total_zero_eq (hh : H ⊆ M.side) :
    M.full.Z (M.both H H) 0 =
      ∑ S ∈ (H ∪ M.plane).powerset with M.plane ⊆ S,
        block M.half M.plane (H ∪ M.plane) S 0 0 := by
  simpa only [show (0 : Source V) ∘ M.flip = 0 from rfl, zero_add] using
    total_eq M hh (supportedIn_zero H) (supportedIn_zero H)

theorem hit_le_total (hh : H ⊆ M.side) (hp : SupportedIn p H) (hq : SupportedIn q H) :
    hit M H W p q ≤ M.full.Z (M.both H H) (p + q ∘ M.flip) := by
  rw [total_eq M hh hp hq, hit_eq]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · exact le_rfl
  · exact block_nonneg _ _ _ _ _ _

/-- A disjoint disclosure pays the same interior weight in every source
sector and leaves the two source supports in the ordinary exterior. -/
private theorem block_avoid_le (hh : H ⊆ M.side) (hw : W ⊆ H)
    (hp : SupportedIn p W) (hq : SupportedIn q W)
    {S : Finset V} (hs : S ⊆ H ∪ M.plane) (hP : M.plane ⊆ S) (hd : Disjoint S W) :
    block M.half M.plane (H ∪ M.plane) S p q ≤
      block M.half M.plane (H ∪ M.plane) S 0 0 *
        (M.full.Z (M.both H H) (p + q ∘ M.flip) / M.full.Z (M.both H H) 0) := by
  have hwr : W ⊆ (H ∪ M.plane) \ S := fun _ h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hw h), Finset.disjoint_right.mp hd h⟩
  have hr : (H ∪ M.plane) \ S ⊆ H := by
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp hx).resolve_right (fun h => hn (hP h))
  rw [block_factor M.half hP hs (hp.mono hwr) (hq.mono hwr),
    block_factor M.half hP hs (supportedIn_zero _) (supportedIn_zero _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pair_product_le M hr hh p q (hp.mono hwr) (hq.mono hwr)) (block_nonneg _ _ _ _ _ _)

/-- The hit probability is a lower bound for the fraction of mass carried
by hits in any prescribed pair of window source sectors. -/
theorem foldHit_mul_Z_le_hit (hh : H ⊆ M.side) (hw : W ⊆ H)
    (hp : SupportedIn p W) (hq : SupportedIn q W) :
    BoxHit.foldHit M H W * M.full.Z (M.both H H) (p + q ∘ M.flip) ≤ hit M H W p q := by
  let Z := M.full.Z (M.both H H)
  let a := p + q ∘ M.flip
  have bound : Z a - hit M H W p q ≤ (Z 0 - hit M H W 0 0) * (Z a / Z 0) := by
    change M.full.Z _ _ - _ ≤ (M.full.Z _ _ - _) * _
    rw [total_eq M hh (hp.mono hw) (hq.mono hw), total_zero_eq M hh,
      hit_eq, hit_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun S hS => ?_
    by_cases hd : Disjoint S W
    · simp only [hd, not_true_eq_false, ite_false, sub_zero]
      exact block_avoid_le M hh hw hp hq (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
        (Finset.mem_filter.mp hS).2 hd
    · simp only [ite_eq_left hd, sub_self, zero_mul, le_refl]
  have hz : Z 0 ≠ 0 := (M.full.Z_pos _).ne'
  rw [sub_mul, mul_div_cancel₀ _ hz] at bound
  change hit M H W 0 0 / Z 0 * Z a ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (sub_le_sub_iff_left _).mp bound

/-- Two independent uniform sign constraints on the window and its image.
The denominator is strictly positive because it contains the vacuum term. -/
def foldSector (H W : Finset V) (b : ZMod 2) : ℝ :=
  ∑ A ∈ subs W b, ∑ B ∈ subs W b, M.full.Z (M.both H H) (src A + src B ∘ M.flip)

theorem sector_pos (H W : Finset V) : 0 < foldSector M H W 0 := by
  have he : ∅ ∈ subs W 0 := by simp
  have hz := M.full.Z_pos (M.both H H)
  refine lt_of_lt_of_le hz ?_
  let f (A B : Finset V) := M.full.Z (M.both H H) (src A + src B ∘ M.flip)
  have hn (A B) : 0 ≤ f A B := M.full.Z_nonneg _ _
  have hz' : M.full.Z (M.both H H) 0 = f ∅ ∅ := by
    simp only [f, src_empty, show (0 : Source V) ∘ M.flip = 0 from rfl, zero_add]
  rw [hz']
  exact (Finset.single_le_sum (f := f ∅) (fun B _ => hn ∅ B) he).trans
    (Finset.single_le_sum (f := fun A => ∑ B ∈ subs W 0, f A B)
      (fun A _ => Finset.sum_nonneg fun B _ => hn A B) he)

/-- The finite wiring comparison before passage to a field limit. -/
theorem foldHit_mul_sector_le (hh : H ⊆ M.side) (hw : W ⊆ H) :
    BoxHit.foldHit M H W * foldSector M H W 0 ≤ foldSector M H W 1 := by
  unfold foldSector
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ A ∈ subs W 0, ∑ B ∈ subs W 0, hit M H W (src A) (src B) :=
      Finset.sum_le_sum fun _ ha => Finset.sum_le_sum fun _ hb =>
        foldHit_mul_Z_le_hit M hh hw (src_supported (mem_subs.mp ha).1)
          (src_supported (mem_subs.mp hb).1)
    _ = _ := sum_hit_eq M H W
    _ ≤ _ := Finset.sum_le_sum fun _ ha => Finset.sum_le_sum fun _ hb =>
      hit_le_total M hh (src_supported ((mem_subs.mp ha).1.trans hw))
        (src_supported ((mem_subs.mp hb).1.trans hw))

end IsingI.Wire
end
