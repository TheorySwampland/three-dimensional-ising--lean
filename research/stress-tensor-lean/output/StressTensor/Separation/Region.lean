module

public import StressTensor.Separation.Continuation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Removing used points from the open chamber. On this chamber,
disjointness of the full orbits is equivalent to ordinary inequality. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT.Radial
open scoped Topology

variable {E : MatrixElement} {x y : Point 2} {D X : Set (Point 2)}

theorem Chamber.ne_zero (hx : Chamber x) : x ≠ 0 := by
  intro h
  exact hx.1.ne' (congrFun h 0)

theorem Chamber.orbit (hx : Chamber x) {g a : Fin 4} (h : act g x = act a x) : g = a := by
  obtain ⟨hx,hy⟩ := hx
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases g <;> fin_cases a <;> norm_num [act] at h0 h1 ⊢ <;> linarith

theorem Apart.ne (h : Apart x y) : x ≠ y := fun hxy => h 0 0 (congrArg _ hxy)

theorem Apart.symm (h : Apart x y) : Apart y x := fun g a => (h a g).symm

theorem Chamber.apart (hx : Chamber x) (hy : Chamber y) (h : x ≠ y) : Apart x y := by
  intro g a he
  apply h
  funext i
  have hab : |x i| = |y i| := by rw [← act_abs g, he, act_abs]
  fin_cases i
  · simpa only [Fin.zero_eta, abs_of_pos hx.1, abs_of_pos hy.1] using hab
  · change |x 1| = |y 1| at hab
    rw [abs_of_pos hx.2, abs_of_pos hy.2] at hab
    exact hab
  · simpa [act] using congrFun he 2

def Window (D : Set (Point 2)) : Prop := ∀ x ∈ D, Chamber x

def remove (D : Set (Point 2)) (x y : Point 2) := {z | z ∈ D ∧ z ≠ x ∧ z ≠ y}

theorem Window.remove (h : Window D) (x y : Point 2) : Window (Separation.remove D x y) :=
  fun z hz => h z hz.1

theorem remove_open (h : IsOpen D) (x y : Point 2) : IsOpen (remove D x y) :=
  h.inter ((isOpen_ne_fun continuous_id (continuous_const (y := x))).inter
    (isOpen_ne_fun continuous_id (continuous_const (y := y))))

theorem remove_nonempty (h : IsOpen D) (hn : D.Nonempty) (x y : Point 2) :
    (remove D x y).Nonempty := by
  have hd : Dense ({x,y} : Set (Point 2))ᶜ :=
    (Set.finite_singleton y |>.insert x).countable.dense_compl ℝ
  obtain ⟨z,hz,hs⟩ := hd.inter_open_nonempty D h hn
  exact ⟨z,hz,by simpa [not_or] using hs⟩

theorem remove_subset (h : X ⊆ D) (x y : Point 2) : remove X x y ⊆ remove D x y :=
  fun _ hz => ⟨h hz.1,hz.2⟩

theorem pairs.insert (he : pairs E X) (hw : Window X) {a : Fin 4} (ha : a ≠ 0)
    (hx : x ∈ X) : pairs (B E a x) (remove X x x) := by
  intro l hl hp
  apply he ((a,x) :: l)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨ha,hx⟩
    exact ⟨(hl b hb).1,(hl b hb).2.1⟩
  rw [List.pairwise_cons]
  exact ⟨fun b hb => (hw x hx).apart (hw _ (hl b hb).2.1) (hl b hb).2.2.1.symm,hp⟩

theorem pairs.two (he : pairs E X) (hw : Window X) {a b : Fin 4} (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    B (B E b y) a x [] = 0 := by
  exact ((he.insert hw hb hy).insert (hw.remove _ _) ha ⟨hx,hne,hne⟩) [] (by simp) (by simp)

end StressTensor.Separation
end
