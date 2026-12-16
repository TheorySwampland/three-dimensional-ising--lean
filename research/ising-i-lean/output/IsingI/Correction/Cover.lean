module

public import IsingI.BoxHit.Definition
public import IsingI.Saturation
public import NonGaussianQFT.Cutoff.Card
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.ContactKernel

/-! A maximal family of disjoint half-radius boxes gives a deterministic
cover with at most a constant times the volume ratio many centers. -/

@[expose] public section
noncomputable section
namespace IsingI.Correction

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
open IsingI.BoxHit Filter
open scoped Topology

/-- The centers are in the original tent box. Their radius-`r` neighborhoods
cover it, and their number is controlled before sampling the attached set. -/
def IsCover (a : Site) (s r : ℕ) (O : Finset Site) : Prop :=
  O ⊆ translate a (box s) ∧
  (∀ x ∈ translate a (box s), ∃ o ∈ O, x - o ∈ box r) ∧
  (O.card : ℝ) * (r : ℝ)^3 ≤ 125 * (s : ℝ)^3

private theorem box_difference {x y z : Site} {r : ℕ}
    (hx : z - x ∈ box (r / 2)) (hy : z - y ∈ box (r / 2)) :
    x - y ∈ box r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at hx hy ⊢
  intro i
  have := hx i
  have := hy i
  omega

private theorem half_box_subset {x y a : Site} {s r : ℕ}
    (hrs : r ≤ s) (hx : x - a ∈ box s) (hy : y - x ∈ box (r / 2)) :
    y - a ∈ box (2 * s) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at hx hy ⊢
  intro i
  have := hx i
  have := hy i
  omega

private theorem maximal_disjoint (U : Finset Site) (D : Site → Finset Site) :
    ∃ O : Finset Site, O ⊆ U ∧ (O : Set Site).PairwiseDisjoint D ∧
      ∀ x ∈ U, x ∈ O ∨ ∃ o ∈ O, ¬Disjoint (D x) (D o) := by
  classical
  let families := U.powerset.filter fun S : Finset Site => (S : Set Site).PairwiseDisjoint D
  have hne : families.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨O, hO, hmax⟩ := families.exists_max_image Finset.card hne
  obtain ⟨hsub, hdisj⟩ := Finset.mem_filter.mp hO
  have hU := Finset.mem_powerset.mp hsub
  refine ⟨O, hU, hdisj, fun x hx => ?_⟩
  by_cases hxo : x ∈ O
  · exact Or.inl hxo
  right
  by_contra! hξ
  have hmem : insert x O ∈ families := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hU), ?_⟩
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hxo]
    exact ⟨hdisj, hξ⟩
  have h := hmax _ hmem
  rw [Finset.card_insert_of_notMem hxo] at h
  omega

/-- Pack disjoint translates of a half-radius box. Two such translates that
intersect have centers at sup distance at most the full radius. -/
theorem exists_cover (a : Site) {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    ∃ O, IsCover a s r O := by
  let D (x : Site) := translate x (box (r / 2))
  obtain ⟨O, hO, hdisj, hmax⟩ := maximal_disjoint (translate a (box s)) D
  refine ⟨O, hO, ?_, ?_⟩
  · intro x hx
    rcases hmax x hx with h | ⟨o, ho, hxo⟩
    · exact ⟨x, h, by simp [box, Fintype.mem_piFinset]⟩
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp hxo
    exact ⟨o, ho, box_difference (mem_translate.mp hz) (mem_translate.mp hz')⟩
  · have hsub : O.biUnion D ⊆ translate a (box (2*s)) := by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
      exact mem_translate.mpr (half_box_subset hrs (mem_translate.mp (hO hx))
        (mem_translate.mp hyx))
    have hcard := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    rw [Finset.card_biUnion hdisj] at hcard
    simp only [D, translate, Finset.card_map, Finset.sum_const, smul_eq_mul,
      Nat.cast_mul] at hcard
    have hlow : (r : ℝ)^3 ≤ ((box (r / 2)).card : ℝ) := by
      rw [box_card_cast]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show r ≤ 2 * (r/2) + 1 by omega)
    have hu := card_box_mul_le 2 s (hr.trans_le hrs)
    norm_num at hu
    exact (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg O.card)).trans (hcard.trans hu)

variable {ν : CriticalState} {d t N n r M : ℕ} {α B ρ : ℝ}
  {a : Site} {O : Finset Site} {i : Fin 3}

/-- A bad center tests the same event as the box prefix bound. -/
def bad (ν : CriticalState) (d t N r : ℕ) (α : ℝ) (O A : Finset Site) :=
  O.filter fun o => ¬ Disjoint A (translate o (box r)) ∧
    prefixScore ν d t N N o A < α * (N : ℝ)

/-- Every unsaturated attached site of the tent lies in a bad box. -/
theorem IsCover.unsaturated (hO : IsCover a (rad d t N 0) r O)
    (hd : 2 ≤ d) (ht : 0 < t) (hn : 0 < n) (hnN : n ≤ N) (hr : r ≤ t)
    (hα : 0 < α) (A : Finset Site) :
    let v := shift a (tent (rad d t N 0))
    let F := fill v (layer ν d t N n α a A) (α * (n : ℝ)) N
    ∀ x ∈ A, x ∈ v.support → F x ≠ v x →
      ∃ o ∈ bad ν d t N r α O A, x - o ∈ box r := by
  intro v F x hx hs hF
  have hbox : x ∈ translate a (box (rad d t N 0)) := by
    apply mem_translate.mpr
    apply support_tent_subset
    simpa only [v, Finsupp.mem_support_iff, shift_apply] using hs
  obtain ⟨o, ho, hxo⟩ := hO.2.1 x hbox
  exact ⟨o, Finset.mem_filter.mpr ⟨ho, Finset.not_disjoint_iff.mpr ⟨x, hx, mem_translate.mpr hxo⟩,
    prefixScore_lt_of_fill_ne ν hd ht hn hnN hr hα hs hxo hF⟩, hxo⟩

/-- Sum the box estimates on a deterministic set of centers. No independence
between the box events is required. -/
theorem IsCover.bad_card (hO : IsCover a (rad d t N 0) r O)
    (ht : 0 < t) (hM : M * r ≤ t) (ha : 3 * (rad d t N 0 : ℤ) ≤ 2 * a i)
    (h : HasBoxPrefixTail ν d r M α B ρ) :
    let s := rad d t N 0
    ∀ᶠ R in atTop, attached R i (fun A => ((bad ν d t N r α O A).card : ℝ)) ≤
      (O.card : ℝ) * (B * ((boxSusceptibility ν s / (s : ℝ)^3) /
        (boxSusceptibility ν r / (r : ℝ)^3)) * ρ^N) := by
  intro s
  let E (o : Site) (A : Finset Site) := if ¬ Disjoint A (translate o (box r)) ∧
    prefixScore ν d t N N o A < α * (N : ℝ) then (1 : ℝ) else 0
  let H := B * ((boxSusceptibility ν s / (s : ℝ)^3) /
    (boxSusceptibility ν r / (r : ℝ)^3)) * ρ^N
  have hsum (A : Finset Site) : ((bad ν d t N r α O A).card : ℝ) = ∑ o ∈ O, E o A := by
    simp only [E, bad, Finset.sum_boole]
  have htail : ∀ᶠ R in atTop, ∀ o ∈ O, attached R i (E o) ≤ H := by
    apply (eventually_all_finset _).mpr
    intro o ho
    apply h t N N ht le_rfl (by simpa only [rad_last] using hM) i o
    apply patch_height ha
    apply mem_translate.mpr
    exact mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp (mem_translate.mp (hO.1 ho))).trans (Nat.le_add_right _ _))
  filter_upwards [htail] with R hR
  simp only [hsum, attached_sum]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul O (fun o => attached R i (E o)) H hR

private theorem cancel_volume {x y r s O B J L ρ q : ℝ} {N : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : 0 < s) (hB : 0 < B) (hJ : 0 < J)
    (hρ : 0 < ρ) (hO : O * r^3 ≤ 125 * s^3)
    (hχ : x^2 / s^3 ≤ J * (y^2 / r^3) * (L^2)^N) (hL : L^2 * ρ ≤ q) :
    r^3 / y * (O * (B * ((x / s^3) / (y / r^3)) * ρ^N)) ≤
      125 * B * J * q^N * (s^3 / x) := by
  calc
    _ = (B * ρ^N / (y^2 / r^3) / x) * (O * r^3) * (x^2 / s^3) := by
      field_simp
    _ ≤ (B * ρ^N / (y^2 / r^3) / x) * (125 * s^3) * (J * (y^2 / r^3) * (L^2)^N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hO (by positivity)) hχ
        (by positivity) (by positivity)
    _ = 125 * B * J * (L^2 * ρ)^N * (s^3 / x) := by
      rw [mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL _) (by positivity))
      (by positivity)

/-- Charging each bad box at scale `r` cancels its absolute volume against
the count of centers. The remaining ratio is exactly the record ratio. -/
theorem IsCover.terminal (hO : IsCover a (rad d t N 0) r O)
    (hd : 2 ≤ d) (hr : 0 < r) (ht : 0 < t) (hM : M * r ≤ t)
    (ha : 3 * (rad d t N 0 : ℤ) ≤ 2 * a i)
    (h : HasBoxPrefixTail ν d r M α B ρ) (hB : 0 < B) (hρ : 0 < ρ)
    {J L q : ℝ} (hJ : 0 < J) (hL : L^2 * ρ ≤ q) :
    let s := rad d t N 0
    boxSusceptibility ν s ^ 2 / (s : ℝ)^3 ≤
      J * (boxSusceptibility ν r ^ 2 / (r : ℝ)^3) * (L^2)^N →
    ∀ᶠ R in atTop, attached R i (fun A =>
      (r : ℝ)^3 / boxSusceptibility ν r * ((bad ν d t N r α O A).card : ℝ)) ≤
      125 * B * J * q^N * ((s : ℝ)^3 / boxSusceptibility ν s) := by
  intro s hχ
  have hs : 0 < s := rad_pos (by omega) ht _ _
  have hy := ν.boxSusceptibility_pos r
  filter_upwards [hO.bad_card ht hM ha h] with R hR
  rw [attached_const_mul]
  exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans
    (cancel_volume (ν.boxSusceptibility_pos s) hy (by positivity) (by positivity) hB hJ hρ
      hO.2.2 hχ hL)

end IsingI.Correction
end
