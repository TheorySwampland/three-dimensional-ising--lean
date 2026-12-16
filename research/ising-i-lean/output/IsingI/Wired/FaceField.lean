module

public import IsingI.Wired.Field
import IsingI.Barrier.GKS

/-! A face source is a translated plane source after a coordinate swap
and, if needed, reversal of every bond orientation. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

private theorem mean_transpose {V : Type*} [Fintype V]
    (K : V → V → ℝ) (g : V → ℝ) (x : V) :
    mean (fun i j => K j i) g x = mean K g x := by
  have hmass (σ : V → Bool) : mass (fun i j => K j i) g σ = mass K g σ := by
    unfold mass hamiltonian
    rw [Finset.sum_comm]
    refine congrArg Real.exp (congrArg (fun a => a + ∑ u, g u * sgn (σ u)) ?_)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  simp only [mean, average, part, hmass]

private theorem J_le_of_steps {D E : Finset Site} {x y : ↥D} {u v : ↥E}
    (p : Equiv.Perm (Fin 3))
    (h : ∀ i : Fin 3, y.val = x.val + Pi.single i 1 →
      v.val = u.val + Pi.single (p i) 1) :
    J D x y ≤ J E u v := by
  unfold J
  conv_rhs => rw [← Equiv.sum_comp p]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : y.val = x.val + Pi.single i 1
  · rw [ite_eq_left hi, ite_eq_left (h i hi)]
  · rw [ite_eq_right hi]
    exact ite_nonneg criticalBeta_nonneg le_rfl

private def move (n : ℕ) (d : Fin 3 × Bool) (x : Site) : Site :=
  fun j => (n : ℤ) +
    if d.2 then -x ((Equiv.swap 0 d.1) j) else x ((Equiv.swap 0 d.1) j)

private theorem move_injective (n : ℕ) (d : Fin 3 × Bool) :
    Function.Injective (move n d) := by
  intro x y he
  ext j
  have h := congrFun he ((Equiv.swap 0 d.1) j)
  cases hb : d.2 <;> simpa [move, hb] using h

private theorem move_step (n : ℕ) (d : Fin 3 × Bool) (x : Site) (i : Fin 3) :
    move n d (x + Pi.single i 1) =
      if d.2 then move n d x - Pi.single ((Equiv.swap 0 d.1) i) 1
      else move n d x + Pi.single ((Equiv.swap 0 d.1) i) 1 := by
  ext j
  have hp : (Equiv.swap 0 d.1) j = i ↔ j = (Equiv.swap 0 d.1) i := by
    rw [← (Equiv.swap 0 d.1).injective.eq_iff (a := j) (b := (Equiv.swap 0 d.1) i),
      Equiv.swap_apply_self]
  cases hb : d.2 <;> simp [move, hb, Pi.single_apply, hp] <;> omega

/-- Uniform plane control gives the same bound for each of the six
individual contributions to the plus-boundary field. -/
theorem faceField_le {n : ℕ} {A : ℝ} (h : AtLevel n A) (d : Fin 3 × Bool) :
    mean (J (box n)) (faceField n d) (center n) ≤ A := by
  let D := (box n).image (move n d)
  let e : ↥(box n) ↪ ↥D := {
    toFun x := ⟨move n d x.val, Finset.mem_image_of_mem _ x.property⟩
    inj' x y he := Subtype.ext (move_injective n d (congrArg Subtype.val he)) }
  have hwall (x : ↥(box n)) : faceField n d x ≤ wall D (e x) := by
    change faceField n d x ≤ if move n d x.val 0 = 0 then criticalBeta else 0
    have he : move n d x.val 0 = 0 ↔ x.val d.1 = if d.2 then (n : ℤ) else -(n : ℤ) := by
      cases hb : d.2 <;> simp [move, hb] <;> omega
    simp only [faceField, he, le_refl]
  have hc : (e (center n)).val 0 = (n : ℤ) := by
    change move n d 0 0 = _
    simp [move]
  refine le_trans ?_ (h D (e (center n)) hc)
  cases hb : d.2 with
  | false =>
    refine Barrier.mean_le_of_embedding e (J_nonneg _) (J_nonneg _)
      (faceField_nonneg _ _) (wall_nonneg _) ?_ hwall _
    intro x y
    refine J_le_of_steps (Equiv.swap 0 d.1) ?_
    intro i hi
    change move n d y.val = move n d x.val + _
    rw [hi, move_step, hb]
    rfl
  | true =>
    rw [← mean_transpose]
    refine Barrier.mean_le_of_embedding e (fun i j => J_nonneg _ j i) (J_nonneg _)
      (faceField_nonneg _ _) (wall_nonneg _) ?_ hwall _
    intro x y
    refine J_le_of_steps (Equiv.swap 0 d.1) ?_
    intro i hi
    change move n d y.val = move n d x.val + _
    rw [hi, move_step, hb, ite_eq_left rfl, sub_add_cancel]

/-- The DSS influence bound costs a factor two for each of the six faces. -/
theorem wiredArm_le {n : ℕ} {A : ℝ} (h : AtLevel n A) : wiredArm (n+1) ≤ 12 * A := by
  rw [← mean_boundaryField, boundaryField]
  calc
    _ ≤ 2 * ∑ d, mean (J (box n)) (faceField n d) (center n) :=
      mean_sum_le (J_nonneg _) Finset.univ _ (faceField_nonneg n) _
    _ ≤ 2 * ∑ _d : Fin 3 × Bool, A :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => faceField_le h d) (by norm_num)
    _ = 12 * A := by simp; ring

end IsingI.Wall
end
