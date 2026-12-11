module

public import NonGaussianQFT.Grid.Fold
public import NonGaussianQFT.Fold.Law

/-! Expectations over the sites attached to the reflection plane, expressed
in lattice coordinates. The attached set includes the whole plane in the
box and is contained in its closed positive half. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

/-- The folded vacuum law, with vertices viewed as lattice sites. -/
def attached (r : ℕ) (i : Fin 3) (F : Finset Site → ℝ) : ℝ :=
  (foldedBox r i).attach fun A => F (A.map (Function.Embedding.subtype _))

variable (r : ℕ) (i : Fin 3)

theorem attached_one : attached r i (fun _ => 1) = 1 := (foldedBox r i).attach_one

@[simp] theorem attached_const (c : ℝ) : attached r i (fun _ => c) = c :=
  (foldedBox r i).attach_const c

theorem attached_add (F H : Finset Site → ℝ) :
    attached r i (fun A => F A + H A) = attached r i F + attached r i H :=
  (foldedBox r i).attach_add _ _

theorem attached_mul (F : Finset Site → ℝ) (c : ℝ) :
    attached r i (fun A => F A * c) = attached r i F * c :=
  (foldedBox r i).attach_mul _ _

theorem attached_const_mul (c : ℝ) (F : Finset Site → ℝ) :
    attached r i (fun A => c * F A) = c * attached r i F := by
  simp only [mul_comm c, attached_mul]

theorem attached_sub (F H : Finset Site → ℝ) :
    attached r i (fun A => F A - H A) = attached r i F - attached r i H := by
  simpa only [mul_neg_one, sub_eq_add_neg] using
    (attached_add r i F (fun A => H A * (-1))).trans
      (congrArg (attached r i F + ·) (attached_mul r i H (-1)))

theorem attached_sum {ι : Type} (S : Finset ι) (F : ι → Finset Site → ℝ) :
    attached r i (fun A => ∑ j ∈ S, F j A) = ∑ j ∈ S, attached r i (F j) :=
  (foldedBox r i).attach_sum S (fun j A => F j (A.map (Function.Embedding.subtype _)))

variable {r : ℕ} {i : Fin 3} {F H : Finset Site → ℝ} {x : Site}

theorem attached_mono (h : ∀ A, F A ≤ H A) : attached r i F ≤ attached r i H :=
  (foldedBox r i).attach_mono fun _ => h _

theorem attached_nonneg (h : ∀ A, 0 ≤ F A) : 0 ≤ attached r i F := by
  rw [← attached_const r i 0]
  exact attached_mono h

private theorem attach_mono_support {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (M : FoldedGraph V E) {f g : Finset V → ℝ}
    (h : ∀ A ⊆ M.front, M.plane ⊆ A → f A ≤ g A) :
    M.attach f ≤ M.attach g := by
  unfold FoldedGraph.attach Graph.fold Graph.two
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ =>
    Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_) M.vacuum_pos.le
  by_cases hn : M.half.mass M.front (0 + t) n = 0
  · simp only [hn, zero_mul, le_refl]
  by_cases hm : M.half.mass M.front (0 + t) m = 0
  · simp only [hm, mul_zero, zero_mul, le_refl]
  have hu := Finset.union_subset (M.half.occupied_subset_of_mass_ne_zero hn)
    (M.half.occupied_subset_of_mass_ne_zero hm)
  exact mul_le_mul_of_nonneg_left
    (h _ (M.half.reached_subset hu Finset.subset_union_right) (M.half.subset_reached _ _))
    (mul_nonneg (M.half.mass_nonneg _ _ _) (M.half.mass_nonneg _ _ _))

/-- Only plane-containing subsets of the closed positive half need to be tested. -/
theorem attached_mono_on (h : ∀ A ⊆ (box r).filter (fun z => 0 ≤ z i),
    (box r).filter (fun z => z i = 0) ⊆ A → F A ≤ H A) : attached r i F ≤ attached r i H := by
  unfold attached
  refine attach_mono_support _ fun A hA hp => h _ ?_ ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨a.property, foldedBox_mem_front.mp (hA ha)⟩
  · intro x hx
    obtain ⟨hx, hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_map.mpr ⟨⟨x, hx⟩, hp (foldedBox_mem_plane.mpr hz), rfl⟩

theorem attached_congr_on (h : ∀ A ⊆ (box r).filter (fun z => 0 ≤ z i),
    (box r).filter (fun z => z i = 0) ⊆ A → F A = H A) : attached r i F = attached r i H :=
  le_antisymm (attached_mono_on fun A hA hp => (h A hA hp).le)
    (attached_mono_on fun A hA hp => (h A hA hp).ge)

/-- The attachment probability is the correlation with the reflected site. -/
theorem attached_pin (hx : x ∈ box r) (hxpos : 0 < x i) :
    attached r i (fun A => if x ∈ A then 1 else 0) = G (box r) x (reflectSite i x) := by
  let v : ↥(box r) := ⟨x, hx⟩
  have hv : v ∈ (foldedBox r i).side := foldedBox_mem_side.mpr hxpos
  have he (A : Finset ↥(box r)) : x ∈ A.map (Function.Embedding.subtype _) ↔ v ∈ A :=
    Finset.mem_map' _ (a := v)
  simpa only [attached, he, foldedBox_pairValue, foldedBox_flip_val] using
    (foldedBox r i).attach_pin hv

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
