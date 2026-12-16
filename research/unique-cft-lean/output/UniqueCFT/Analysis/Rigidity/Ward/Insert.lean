module

public import UniqueCFT.Analysis.Rigidity.Ward.Slots
import Mathlib.Tactic.Abel

/-! An order-lowering derivative acts once on the expectation and
once on each mark. When it reaches a generator on the same slot the
commutator is the local flux. On different slots the two operations
commute exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place)
open Finset

variable {ι E F V : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {p Q : E →L[ℝ] F}

def insert (p Q : E →L[ℝ] F) (v : ι → E) (j : ι) : ι → F :=
  Function.update (p ∘ v) j (Q (v j))

theorem slot_map (hp : ∀ x, p (A x) = D (p x)) (v : ι → E) (i : ι) :
    p ∘ slot A v i = slot D (p ∘ v) i := by
  funext j
  by_cases he : j = i <;> simp [he,slot,hp]

theorem slot_insert_ne (hp : ∀ x, p (A x) = D (p x)) (v : ι → E) {i j : ι} (hij : j ≠ i) :
    insert p Q (slot A v i) j = slot D (insert p Q v j) i := by
  funext k
  by_cases hi : k = i
  · simp [hi,insert,slot,hij.symm,hp]
  by_cases hj : k = j
  · simp [hj,insert,slot,hij]
  simp [insert,slot,hi,hj]

variable [Fintype ι] {K : Kernel ι F V} {x : Config ι}

omit [Fintype ι] in
theorem Slots.slot_insert (hk : Slots K x)
    (hq : ∀ y, Q (A y) = D (Q y) + S (p y)) (v : ι → E) (i : ι) :
    K x (insert p Q (slot A v i) i) =
      K x (slot D (insert p Q v i) i) + K x (slot S (p ∘ v) i) := by
  have he : insert p Q (slot A v i) i = Function.update (p ∘ v) i (D (Q (v i)) + S (p (v i))) := by
    funext j
    by_cases hj : j = i <;> simp [insert,slot,hj,hq]
  rw [he,hk.add]
  simp [insert,slot]

theorem Slots.sum_insert (hk : Slots K x)
    (hp : ∀ y, p (A y) = D (p y)) (hq : ∀ y, Q (A y) = D (Q y) + S (p y))
    (v : ι → E) (i : ι) :
    (∑ j, K x (insert p Q (slot A v i) j)) =
      (∑ j, K x (slot D (insert p Q v j) i)) + K x (slot S (p ∘ v) i) := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _
    (fun j => K x (slot D (insert p Q v j) i)) (mem_univ i),hk.slot_insert hq,add_assoc]
  exact congrArg (· + _) (sum_congr rfl fun j hj =>
    congrArg (K x) (slot_insert_ne hp v (mem_erase.mp hj).1))

def response (p Q : E →L[ℝ] F) (K I : Kernel ι F V) (x : Config ι) (v : ι → E) :=
  I x (p ∘ v) + ∑ j, K x (insert p Q v j)

def source (Y : Velocity) (S : F →L[ℝ] F) (K : Kernel ι F V)
    (x : Config ι) (v : ι → F) :=
  ∑ i, Y.scale (place x i) • K x (slot S v i)

theorem Slots.drive_response (hk : Slots K x)
    (hp : ∀ y, p (A y) = D (p y)) (hq : ∀ y, Q (A y) = D (Q y) + S (p y))
    (I : Kernel ι F V) (Y : Velocity) (v : ι → E) :
    drive Y A (response p Q K I) x v =
      (drive Y D I x (p ∘ v) + source Y S K x (p ∘ v)) +
        ∑ j, drive Y D K x (insert p Q v j) := by
  unfold drive response source
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => Y.scale (place x i) •
    (K x (slot D (insert p Q v j) i) - (3:ℝ) • K x (insert p Q v j))),
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [slot_map hp,hk.sum_insert hp hq,← smul_sum,sum_sub_distrib,← smul_sum]
  simp only [smul_add,smul_sub]
  abel

end UniqueCFT.Rigidity.Ward
end
