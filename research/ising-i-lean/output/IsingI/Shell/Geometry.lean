module

public import IsingI.WireBound.Field

/-!
# Spreading a point by lattice reflections

A reflection is admissible when the source cube stays on the inner side
of its mirror. Two diagonal mirrors leave independent displacements on
the transverse axes. An axial mirror supplies the third parameter.
-/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A finite sequence of coordinate and face-diagonal reflections.
The mirror may pass through the point being reflected. -/
inductive Reflection (o : Site) (r : ℕ) : Site → Site → Prop
  | coord (x : Site) (i : Fin 3) (a : ℤ) (ha : a = 1 ∨ a = -1)
      (l : ℕ) (hl : (r : ℤ) + l ≤ a * (x i - o i)) :
      Reflection o r x (Function.update x i (x i - 2 * a * l))
  | diag (x : Site) (i j : Fin 3) (hij : i ≠ j) (a b : ℤ)
      (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
      (l : ℕ) (hl : 2 * (r : ℤ) + l ≤ a * (x i - o i) + b * (x j - o j)) :
      Reflection o r x (Function.update (Function.update x i (x i - a * l)) j (x j - b * l))
  | trans {x y z : Site} : Reflection o r x y → Reflection o r y z → Reflection o r x z

private theorem signed_axis (z : ℤ) :
    ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ a * z = z.natAbs := by
  rcases le_total 0 z with h | h
  · exact ⟨1, Or.inl rfl, by rw [one_mul]; omega⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; omega⟩

private theorem transverse (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1, 2, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨0, 1, by decide⟩

private theorem signed_sub {a : ℤ} (ha : a = 1 ∨ a = -1) (x y l : ℤ) :
    a * (x - a * l - y) = a * (x - y) - l := by
  rcases ha with rfl | rfl <;> ring

private theorem signed_sub_two {a : ℤ} (ha : a = 1 ∨ a = -1) (x y l : ℤ) :
    a * (x - 2 * a * l - y) = a * (x - y) - 2 * l := by
  rcases ha with rfl | rfl <;> ring

/-- Each point at radius 16s can be reflected to s³ distinct points
outside the separator at radius 3r. -/
theorem spread {o x : Site} {r s : ℕ} (hrs : r ≤ s)
    (hx : latticeRadius (x-o) = 16*s) :
    ∃ y : Fin s × Fin s × Fin s → Site, Function.Injective y ∧
      ∀ v, 3*r < latticeRadius (y v - o) ∧ Reflection o r x (y v) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => ((x - o) i).natAbs)
  change latticeRadius (x - o) = (x i - o i).natAbs at hi
  obtain ⟨j, k, hij, hik, hjk⟩ := transverse i
  obtain ⟨a, ha, ha'⟩ := signed_axis (x i - o i)
  obtain ⟨b, hb, hb'⟩ := signed_axis (x j - o j)
  obtain ⟨c, hc, hc'⟩ := signed_axis (x k - o k)
  let Y (v : Fin s × Fin s × Fin s) :=
    Function.update (Function.update x i (x i - a * v.1.val)) j (x j - b * v.1.val)
  let Z (v : Fin s × Fin s × Fin s) :=
    Function.update (Function.update (Y v) i (Y v i - a * v.2.1.val)) k (Y v k - c * v.2.1.val)
  let y (v : Fin s × Fin s × Fin s) :=
    Function.update (Z v) i (Z v i - 2 * a * v.2.2.val)
  have hY (v) : a * (Y v i - o i) = a * (x i - o i) - v.1.val := by
    simp only [Y, Function.update_of_ne hij, Function.update_self, signed_sub ha]
  have hZ (v) : a * (Z v i - o i) = a * (Y v i - o i) - v.2.1.val := by
    simp only [Z, Function.update_of_ne hik, Function.update_self, signed_sub ha]
  have h₁ (v) : a * (y v i - o i) = a * (x i - o i) - v.1.val - v.2.1.val - 2 * v.2.2.val := by
    simp only [y, Function.update_self, signed_sub_two ha, hZ, hY]
  have h₂ (v) : b * (y v j - o j) = b * (x j - o j) - v.1.val := by
    simp only [y, Z, Y, Function.update_of_ne hij.symm, Function.update_of_ne hjk,
      Function.update_self, signed_sub hb]
  have hk (v) : Y v k = x k := by
    simp only [Y, Function.update_of_ne hjk.symm, Function.update_of_ne hik.symm]
  have h₃ (v) : c * (y v k - o k) = c * (x k - o k) - v.2.1.val := by
    simp only [y, Z, Function.update_of_ne hik.symm, Function.update_self, hk, signed_sub hc]
  refine ⟨y, ?_, ?_⟩
  · intro v w hvw
    have eq₁ := h₁ v
    have eq₂ := h₂ v
    have eq₃ := h₃ v
    rw [hvw, h₁ w] at eq₁
    rw [hvw, h₂ w] at eq₂
    rw [hvw, h₃ w] at eq₃
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro v
    have hv₁ := v.1.isLt
    have hv₂ := v.2.1.isLt
    have hv₃ := v.2.2.isLt
    constructor
    · refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun l => ((y v - o) l).natAbs)
        (Finset.mem_univ i))
      rw [Pi.sub_apply]
      have hgt : 3 * (r : ℤ) < a * (y v i - o i) := by rw [h₁]; omega
      rcases ha with rfl | rfl
      · rw [one_mul] at hgt
        omega
      · rw [neg_one_mul] at hgt
        omega
    · have hy : Reflection o r x (Y v) :=
        .diag x i j hij a b ha hb v.1.val (by omega)
      have hz : Reflection o r (Y v) (Z v) :=
        .diag (Y v) i k hik a c ha hc v.2.1.val (by rw [hY, hk]; omega)
      exact (hy.trans hz).trans
        (.coord (Z v) i a ha v.2.2.val (by rw [hZ, hY]; omega))

end IsingI.Shell
end
