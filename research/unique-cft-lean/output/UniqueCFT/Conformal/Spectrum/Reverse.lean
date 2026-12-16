module

public import UniqueCFT.Field.GNS.Test
public import UniqueCFT.Field.Spectrum.Cone
public import UniqueCFT.Field.Ordered.Wedge

/-! Adjacent locality on real Schwartz words. All spectator fields are
kept in a joint tensor. Pairwise spacelike ordered words may therefore
be reversed as vectors of the Hilbert completion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped InnerProductSpace ComplexConjugate

def Separated (f g : RealTest) : Prop :=
  ∀ x ∈ tsupport (⇑f), ∀ y ∈ tsupport (⇑g), Spacelike (x-y)

variable (R : WightmanFamily 2) {f g : RealTest}

private def adjacent (u v : List RealTest) (f g : RealTest) :
    Test 2 (u.length + (v.length + 1 + 1)) :=
  (tensor u).conjTensorProduct (tensor (f :: g :: v))

private def left (a b : ℕ) : Fin (a + (b+1+1)) := ⟨a,by omega⟩
private def right (a b : ℕ) : Fin (a + (b+1+1)) := ⟨a+1,by omega⟩

private theorem adjacent_apply (u v : List RealTest) (f g : RealTest)
    (x : Config 2 (u.length + (v.length + 1 + 1))) :
    adjacent u v f g x =
      conj (tensor u (fun i => x (Fin.castAdd (v.length+1+1) i.rev))) *
        ((f (x (left u.length v.length)) : ℂ) *
          ((g (x (right u.length v.length)) : ℂ) *
            tensor v (fun i => x (Fin.natAdd u.length i.succ.succ)))) := by
  rw [adjacent, SchwartzMap.conjTensorProduct_apply, tensor_cons, tensor_cons,
    SchwartzMap.prependField_apply, SchwartzMap.prependField_apply]
  rfl

private theorem adjacent_swap (u v : List RealTest) (f g : RealTest)
    (x : Config 2 (u.length + (v.length + 1 + 1))) :
    adjacent u v g f x = adjacent u v f g (x ∘ Equiv.swap (left u.length v.length)
      (right u.length v.length)) := by
  have ha (i : Fin u.length) :
      Equiv.swap (left u.length v.length) (right u.length v.length)
        (Fin.castAdd (v.length+1+1) i.rev) = Fin.castAdd (v.length+1+1) i.rev := by
    apply Equiv.swap_apply_of_ne_of_ne <;>
      intro h <;> have he := congrArg Fin.val h <;>
      simp only [Fin.val_castAdd, left, right] at he <;> omega
  have hb (i : Fin v.length) :
      Equiv.swap (left u.length v.length) (right u.length v.length)
        (Fin.natAdd u.length i.succ.succ) = Fin.natAdd u.length i.succ.succ := by
    apply Equiv.swap_apply_of_ne_of_ne <;>
      intro h <;> have he := congrArg Fin.val h <;>
      simp only [Fin.val_natAdd, Fin.val_succ, left, right] at he <;> omega
  simp only [adjacent_apply,Function.comp_apply,ha,hb,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem inner_adjacent (h : Separated f g) (u v : List RealTest) :
    ⟪vector R u,vector R (f :: g :: v)⟫_ℂ =
      ⟪vector R u,vector R (g :: f :: v)⟫_ℂ := by
  rw [inner_vector,inner_vector,moment_reverse_append,moment_reverse_append]
  refine R.axioms.locality (u.length + (v.length + 1 + 1)) (left u.length v.length)
    (by change u.length+1 < u.length + (v.length+1+1); omega)
    (adjacent u v f g) (adjacent u v g f) (fun x hx => ?_) (adjacent_swap u v f g)
  rw [adjacent_apply] at hx
  have hp := (mul_ne_zero_iff.mp hx).2
  have hf := (mul_ne_zero_iff.mp hp).1
  have hg := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).2).1
  exact h _ (subset_tsupport _ (Complex.ofReal_ne_zero.mp hf))
    _ (subset_tsupport _ (Complex.ofReal_ne_zero.mp hg))

theorem vector_swap (h : Separated f g) (u : List RealTest) :
    vector R (f :: g :: u) = vector R (g :: f :: u) :=
  (family R).eq_of_vector_inner fun v => inner_adjacent R h v u

theorem weak_locality (h : Separated f g) (u v : List RealTest) :
    ⟪vector R (f :: u),vector R (g :: v)⟫_ℂ =
      ⟪vector R (g :: u),vector R (f :: v)⟫_ℂ := by
  have he (a b : RealTest) : ⟪vector R (a :: u),vector R (b :: v)⟫_ℂ =
      ⟪vector R u,vector R (a :: b :: v)⟫_ℂ := by
    rw [inner_vector,inner_vector,List.reverse_cons,List.append_assoc,List.singleton_append]
  rw [he,he g f,inner_adjacent R h]

theorem vector_cons_eq_append {u : List RealTest} (hu : ∀ g ∈ u, Separated f g) :
    vector R (f :: u) = vector R (u ++ [f]) := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    rw [vector_swap R (hu g List.mem_cons_self),List.cons_append]
    have he := ih (fun a ha => hu a (List.mem_cons_of_mem g ha))
    rw [← algebraic_acts R g,← algebraic_acts R g (u ++ [f]),he]

theorem vector_reverse_of_pairwise {u : List RealTest} (hu : u.Pairwise Separated) :
    vector R u.reverse = vector R u := by
  induction u with
  | nil => rfl
  | cons f u ih =>
    obtain ⟨hf,hp⟩ := List.pairwise_cons.mp hu
    rw [List.reverse_cons,← vector_cons_eq_append R
      (fun g hg => hf g (List.mem_reverse.mp hg)), ← algebraic_acts R f,
      ← algebraic_acts R f u,ih hp]

theorem spacelike_of_right {x y : Point 2} (h : rightWedge (y-x)) :
    Spacelike (x-y) := by
  have hs : (y 0 - x 0)^2 < (y 1 - x 1)^2 := by
    simpa only [sq_abs, Pi.sub_apply] using
      (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h.le)).mpr h
  rw [Spacelike,square_eq,Fin.sum_univ_two]
  simp only [Pi.sub_apply,Fin.succ_zero_eq_one,show (1 : Fin 2).succ = 2 from rfl]
  nlinarith [sq_nonneg (x 2 - y 2)]

end UniqueCFT.GNS.Spectrum.Edge

namespace UniqueCFT.Modular.Bisognano

open QFTInfra.WightmanAxiom

theorem vector_reverse (R : WightmanFamily 2) {n : ℕ} (u : GNS.WedgeWord n) :
    GNS.vector R (List.ofFn u.f).reverse = u.vector R := by
  apply GNS.Spectrum.Edge.vector_reverse_of_pairwise
  exact List.pairwise_ofFn.mpr fun i j hij x hx y hy =>
    GNS.Spectrum.Edge.spacelike_of_right (u.separated i j hij x hx y hy)

end UniqueCFT.Modular.Bisognano
end
