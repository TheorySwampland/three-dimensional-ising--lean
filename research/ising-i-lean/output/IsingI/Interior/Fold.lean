module

public import NonGaussianQFT.Grid.Limit
public import NonGaussianQFT.Grid.Translate
public import NonGaussianQFT.Grid.Fold
import NonGaussianQFT.Fold.Identity

/-! Reflection across a lattice plane for induced subdomains.
The ambient box supplies the common site and bond labels. The part of
the open half-box retained for folding may have arbitrary shape. -/

@[expose] public section
noncomputable section
namespace IsingI.Interior

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

/-- The fold identity and Griffiths monotonicity bound the cost of
restricting an arbitrary symmetric double to one open half. -/
private theorem fold_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (M : FoldedGraph V E) {S : Finset V} (hs : S ⊆ M.side)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    M.full.corr (M.both S S) x y ≤
      M.full.corr S x y + M.full.corr (M.both S S) x (M.flip y) := by
  let D := S ∪ M.plane
  have h (n m : State E) :
      M.half.corrIn (D \ M.half.reached (occupied n ∪ occupied m) M.plane) x y ≤
        M.full.corr S x y := by
    have hsub : D \ M.half.reached (occupied n ∪ occupied m) M.plane ⊆ S := by
      intro z hz
      obtain ⟨hd, hr⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp hd).resolve_right (fun hp => hr (M.half.subset_reached _ _ hp))
    refine (M.half.corrIn_le_corr hsub x y).trans_eq ?_
    simp only [Graph.corr, M.inner S hs]
  have hfold :
      M.half.fold M.plane D 0 0 (fun n m =>
        M.half.corrIn (D \ M.half.reached (occupied n ∪ occupied m) M.plane) x y) ≤
        M.half.fold M.plane D 0 0 (fun _ _ => 1) * M.full.corr S x y := by
    simp only [Graph.fold, Graph.two, Finset.sum_mul, mul_one]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun n _ =>
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h n m)
        (mul_nonneg (M.half.mass_nonneg _ _ _) (M.half.mass_nonneg _ _ _))
  have hx' : x ∈ D := Finset.mem_union_left _ hx
  have hy' : y ∈ D := Finset.mem_union_left _ hy
  rw [M.half.fold_delete_corr Finset.subset_union_right hx' hy',
    M.half.fold_const_one, M.seam_same hs hs hx hy, M.seam_pair hs hs hx hy,
    ← M.join_zero hs hs] at hfold
  apply sub_le_iff_le_add.mp
  rw [Graph.corr, Graph.corr, ← sub_div,
    div_le_iff₀ (M.full.Z_pos _), mul_comm]
  exact hfold

/-- The larger domain can be any subset of a symmetric double, including
any desired part of its fixed plane. The image term is estimated in the
full lattice. -/
theorem cut_positive (ν : CriticalState) (i : Fin 3) {D S : Finset Site}
    (hs : ∀ z ∈ S, 0 < z i)
    (hd : ∀ z ∈ D, z ∈ S ∨ z i = 0 ∨ reflectSite i z ∈ S)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ S) :
    G D x y ≤ G S x y + spinCorrelation ν (reflectSite i y - x) := by
  obtain ⟨r, hD, hS⟩ := ((eventually_subset_box D).and (eventually_subset_box S)).exists
  let M := foldedBox r i
  let A := inside (box r) S
  let a : ↥(box r) := ⟨x, hS hx⟩
  let b : ↥(box r) := ⟨y, hS hy⟩
  have ha : a ∈ A := mem_inside.mpr hx
  have hb : b ∈ A := mem_inside.mpr hy
  have hA : A ⊆ M.side := fun _ h => foldedBox_mem_side.mpr (hs _ (mem_inside.mp h))
  have hsub : inside (box r) D ⊆ M.both A A := by
    intro z hz
    apply M.mem_both.mpr
    rcases hd z.val (mem_inside.mp hz) with h | h | h
    · exact .inl (.inl (mem_inside.mpr h))
    · exact .inl (.inr (foldedBox_mem_plane.mpr h))
    · exact .inr (mem_inside.mpr h)
  calc
    _ = M.full.corrIn (inside (box r) D) a b := (corrIn_inside hD a b).symm
    _ ≤ M.full.corr (M.both A A) a b := M.full.corrIn_le_corr hsub _ _
    _ ≤ M.full.corr A a b + M.full.corr (M.both A A) a (M.flip b) := fold_cut M hA ha hb
    _ ≤ _ := by
      apply add_le_add
      · have he : M.full.corrIn A a b = G S x y := corrIn_inside hS a b
        rw [Graph.corrIn, ite_eq_left ⟨ha, hb⟩] at he
        exact he.le
      · apply (M.full.corr_mono (Finset.subset_univ _) _ _).trans
        exact (foldedBox_pairValue (i := i) a (M.flip b)).le.trans (G_le_spinCorrelation ν _ _ _)

section Reflection

open Grid.BoxFold

variable {r : ℕ}

/-- All bonds stay at the original coupling under the reflection. Normal
bonds reverse orientation, which leaves their two-spin product unchanged. -/
private theorem action_flip (i : Fin 3) (S : Finset ↥(box r)) (σ : BoxConfig r) :
    (graph (box r)).action (S.map (flip r i).toEmbedding) σ =
      (graph (box r)).action S (σ ∘ flip r i) := by
  unfold Graph.action
  symm
  apply Finset.sum_equiv (flipEdge r i)
  · intro e
    simp only [Graph.mem_edges, mem_flip_map]
    rcases flipEdge_ends (i := i) e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      simp only [hl, hr, invol, and_comm]
  · intro e _
    simp only [coupling_eq, Function.comp_apply]
    rcases flipEdge_ends (i := i) e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      simp only [hl, hr, mul_comm]

private theorem Z_flip (i : Fin 3) (S : Finset ↥(box r)) (p : Source ↥(box r)) :
    (graph (box r)).Z (S.map (flip r i).toEmbedding) (p ∘ flip r i) =
      (graph (box r)).Z S p := by
  apply mul_left_cancel₀ (show (2 : ℝ) ^ Fintype.card ↥(box r) ≠ 0 by positivity)
  rw [← Graph.sum_exp_action_mul_character, ← Graph.sum_exp_action_mul_character]
  refine Fintype.sum_equiv ((flip r i).symm.arrowCongr (Equiv.refl Bool)) _ _ fun σ => ?_
  change _ = Real.exp ((graph (box r)).action S (σ ∘ flip r i)) * spinCharacter p (σ ∘ flip r i)
  rw [action_flip]
  apply congrArg (Real.exp _ * ·)
  unfold spinCharacter FiniteSpin.monomial
  exact Fintype.prod_equiv (flip r i) _ _ fun x => by simp only [Function.comp_apply, invol]

private theorem corrIn_flip (i : Fin 3) (S : Finset ↥(box r)) (x y : ↥(box r)) :
    (graph (box r)).corrIn (S.map (flip r i).toEmbedding) (flip r i x) (flip r i y) =
      (graph (box r)).corrIn S x y := by
  have hp : pair (flip r i x) (flip r i y) = pair x y ∘ flip r i := by
    change Current.vertex ((foldedBox r i).flip x) + Current.vertex ((foldedBox r i).flip y) = _
    rw [← FoldedGraph.vertex_comp_flip, ← FoldedGraph.vertex_comp_flip]
    rfl
  have hz : (graph (box r)).Z (S.map (flip r i).toEmbedding) 0 =
      (graph (box r)).Z S 0 := Z_flip i S 0
  simp only [Graph.corrIn, mem_flip_map, invol, Graph.corr, hp, Z_flip, hz]

/-- Reflecting a finite domain together with its endpoints preserves the
free two-point function, even with the zero-extension convention. -/
theorem G_reflect (i : Fin 3) (D : Finset Site) (x y : Site) :
    G (D.map (reflectSite i).toEmbedding) (reflectSite i x) (reflectSite i y) = G D x y := by
  obtain ⟨r, hD, hx, hy⟩ :=
    ((eventually_subset_box D).and ((eventually_subset_box {x}).and
      (eventually_subset_box {y}))).exists
  let a : ↥(box r) := ⟨x, hx (Finset.mem_singleton_self x)⟩
  let b : ↥(box r) := ⟨y, hy (Finset.mem_singleton_self y)⟩
  have hD' : D.map (reflectSite i).toEmbedding ⊆ box r := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact (reflectSite_mem_box_iff i r _).mpr (hD hw)
  have he : inside (box r) (D.map (reflectSite i).toEmbedding) =
      (inside (box r) D).map (flip r i).toEmbedding := by
    ext z
    rw [mem_inside, Finset.mem_map_equiv, mem_flip_map, mem_inside, flip_val]
    rfl
  have h := corrIn_flip i (inside (box r) D) a b
  rw [← he, corrIn_inside hD', corrIn_inside hD] at h
  exact h

end Reflection

/-- Both orientations of the cutting plane give the same image estimate. -/
private theorem cut_origin (ν : CriticalState) (i : Fin 3) {D S : Finset Site}
    (hs : (∀ z ∈ S, 0 < z i) ∨ (∀ z ∈ S, z i < 0))
    (hd : ∀ z ∈ D, z ∈ S ∨ z i = 0 ∨ reflectSite i z ∈ S)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ S) :
    G D x y ≤ G S x y + spinCorrelation ν (reflectSite i y - x) := by
  rcases hs with hpos | hneg
  · exact cut_positive ν i hpos hd hx hy
  let e := (reflectSite i).toEmbedding
  have hs' : ∀ z ∈ S.map e, 0 < z i := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    change 0 < reflectSite i w i
    simpa only [reflectSite_apply, Function.update_self, neg_pos] using hneg w hw
  have hd' : ∀ z ∈ D.map e, z ∈ S.map e ∨ z i = 0 ∨ reflectSite i z ∈ S.map e := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    rcases hd w hw with h | h | h
    · exact .inl ((Finset.mem_map' e).mpr h)
    · right; left
      change reflectSite i w i = 0
      simp [reflectSite_apply, h]
    · exact .inr (.inr ((Finset.mem_map' e).mpr h))
  have h := cut_positive ν i hs' hd' ((Finset.mem_map' e).mpr hx) ((Finset.mem_map' e).mpr hy)
  dsimp only [e, Equiv.toEmbedding_apply] at h
  rw [G_reflect, G_reflect] at h
  have he : reflectSite i (reflectSite i y) - reflectSite i x =
      Function.update (reflectSite i y - x) i (-(reflectSite i y - x) i) := by
    ext j
    by_cases hj : j = i <;> simp [reflectSite_apply, hj, add_comm]
  rwa [he, ν.spinCorrelation_reflect] at h

/-- Cut at an arbitrary integer coordinate. Only the normal coordinate of
the image displacement is needed for the quantitative bound. -/
theorem cut (ν : CriticalState) (i : Fin 3) (a : ℤ) {D S : Finset Site}
    (hs : (∀ z ∈ S, a < z i) ∨ (∀ z ∈ S, z i < a))
    (hd : ∀ z ∈ D, z ∈ S ∨ z i = a ∨ Function.update z i (2 * a - z i) ∈ S)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ u : Site, u i = 2 * a - y i - x i ∧
      G D x y ≤ G S x y + spinCorrelation ν u := by
  let t : Site := Pi.single i (-a)
  have ht (z : Site) : (z + t) i = z i - a := by simp [t, sub_eq_add_neg]
  have hs' : (∀ z ∈ translate t S, 0 < z i) ∨ (∀ z ∈ translate t S, z i < 0) := by
    rcases hs with h | h
    · left
      intro z hz
      have hh := h _ (mem_translate.mp hz)
      simp only [Pi.sub_apply, t, Pi.single_eq_same] at hh
      omega
    · right
      intro z hz
      have hh := h _ (mem_translate.mp hz)
      simp only [Pi.sub_apply, t, Pi.single_eq_same] at hh
      omega
  have hd' : ∀ z ∈ translate t D, z ∈ translate t S ∨ z i = 0 ∨
      reflectSite i z ∈ translate t S := by
    intro z hz
    rcases hd _ (mem_translate.mp hz) with h | h | h
    · exact .inl (mem_translate.mpr h)
    · right; left
      simp only [Pi.sub_apply, t, Pi.single_eq_same] at h
      omega
    · right; right
      rw [mem_translate]
      have he : reflectSite i z - t =
          Function.update (z - t) i (2 * a - (z - t) i) := by
        ext j
        by_cases hj : j = i <;> simp [hj, reflectSite_apply, t]
        ring
      rwa [he]
  refine ⟨reflectSite i (y + t) - (x + t), ?_, ?_⟩
  · simp only [Pi.sub_apply, reflectSite_apply, Function.update_self, ht]
    ring
  · simpa only [G_translate] using
      cut_origin ν i hs' hd' (add_mem_translate.mpr hx) (add_mem_translate.mpr hy)

end IsingI.Interior
end
