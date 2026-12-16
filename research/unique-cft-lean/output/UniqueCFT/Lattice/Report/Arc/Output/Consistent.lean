module

public import UniqueCFT.Lattice.Report.Arc.Output.Step

/-! The Taylor value of the output is a consistent energy. The same
finite-word odds are obtained by following the prescribed order and
by changing one arbitrary letter at the end. Injectivity of the
finite-algebra exponential compares the two computations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Output

open QFTModel.Ising3D Null Radial Posterior Instrument
open Resampling (Word)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {b : Null.Base A} {n m : ℕ} {w : Weight} {a : Y} {q u : A ⊗[ℝ] Space Y}
    {T : Reading b n Y} {F : (Site → Y) → A}

def logStep (a : Y) (F : (Site → Y) → A) (x : Site → Y)
    (z : Word Y m) (d : ↥(box m)) :=
  increment F x (before z (fun _ => a) (rank (box m) d.val)) d (z d)

theorem sum_logStep (hu : Coordinates w u F) (a : Y) (x : Site → Y)
    (z : Word Y m) :
    Resampling.energy w a u m x z = ∑ d, logStep a F x z d := by
  apply (Module.finBasis ℝ A).ext_elem
  intro i
  let l := (Module.finBasis ℝ A).coord i
  change l (Resampling.energy w a u m x z) = l (∑ d, logStep a F x z d)
  rw [Resampling.energy_apply,score,ordered,sum_apply,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he : before z (fun _ => a) (rank (box m) d.val) d = a :=
    ite_eq_right (lt_irrefl _)
  rw [logStep,increment,he,map_sub,Radial.increment,sub_apply,hu,hu]

theorem Origin.partial_weight (h : Origin w a q T F) (hs : Solved w a q T)
    (he : Resampling.RegularEnergy w a q) (ho : Odd n)
    (x : Site → Y) (z : Word Y m) (k : ℕ) :
    expRing b (∑ i : ↥(box m), if rank (box m) i.val < k then logStep a F x z i else 0) =
      wordWeight w a q T m x (before z (fun _ => a) k) := by
  induction k with
  | zero =>
    have hz : before z (fun _ => a) 0 = fun _ => a :=
      funext fun _ => ite_eq_right (Nat.not_lt_zero _)
    simp only [hz,Nat.not_lt_zero,ite_false,Finset.sum_const_zero,expRing_zero,word_base hs]
  | succ k ih =>
    have hadd (i : ↥(box m)) :
        (if rank (box m) i.val < k+1 then logStep a F x z i else 0) =
          (if rank (box m) i.val < k then logStep a F x z i else 0) +
          (if rank (box m) i.val = k then logStep a F x z i else 0) := by
      split_ifs <;> first | omega | simp
    simp_rw [hadd]
    rw [Finset.sum_add_distrib,expRing_add,ih]
    by_cases hk : ∃ i : ↥(box m), rank (box m) i.val = k
    · obtain ⟨i,hi⟩ := hk
      have hn (j : ↥(box m)) (hj : j ≠ i) : rank (box m) j.val ≠ k :=
        fun h' => hj (Subtype.ext (rank_injective j.property i.property (h'.trans hi.symm)))
      have hz : before z (fun _ => a) (k+1) =
          Function.update (before z (fun _ => a) k) i (z i) := by
        funext j
        by_cases hj : j = i
        · rw [hj,Function.update_self,before,ite_eq_left (by omega)]
        have := hn j hj
        rw [Function.update_of_ne hj,before,before]
        simp only [show rank (box m) j.val < k+1 ↔ rank (box m) j.val < k by omega]
      rw [hz,h.step hs he ho,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ hj => ite_eq_right (hn j hj)),ite_eq_left hi,logStep,hi]
    have hn (i : ↥(box m)) : rank (box m) i.val ≠ k := fun hi => hk ⟨i,hi⟩
    have hz : before z (fun _ => a) (k+1) = before z (fun _ => a) k := by
      funext i
      have := hn i
      simp only [before,show rank (box m) i.val < k+1 ↔ rank (box m) i.val < k by omega]
    simp only [ite_eq_right (hn _),Finset.sum_const_zero,expRing_zero,mul_one,hz]

theorem Origin.energy (h : Origin w a q T F) (hs : Solved w a q T)
    (he : Resampling.RegularEnergy w a q) (ho : Odd n) (hu : Coordinates w u F)
    (x : Site → Y) (z : Word Y m) :
    expRing b (Resampling.energy w a u m x z) = wordWeight w a q T m x z := by
  let k := (box m).sup (rank (box m))+1
  have hk (i : ↥(box m)) : rank (box m) i.val < k := Nat.lt_succ_of_le (Finset.le_sup i.property)
  have hz : before z (fun _ => a) k = z := funext fun i => ite_eq_left (hk i)
  rw [sum_logStep hu]
  simpa only [ite_eq_left (hk _),hz] using h.partial_weight hs he ho x z k

theorem Origin.consistent (h : Origin w a q T F) (hs : Solved w a q T)
    (he : Resampling.RegularEnergy w a q) (ho : Odd n) (hu : Coordinates w u F) :
    Resampling.RegularEnergy w a u := by
  intro l k x z d c
  have hh : Resampling.energy w a u k x (Function.update z d c) =
      Resampling.energy w a u k x z + increment F x z d c := by
    apply expRing_injective b
    rw [expRing_add,h.energy hs he ho hu,h.energy hs he ho hu,h.step hs he ho]
  have hi := congrArg l (eq_sub_iff_add_eq'.mpr hh.symm)
  rw [increment,map_sub,map_sub,Resampling.energy_apply,Resampling.energy_apply] at hi
  rw [hu,hu]
  exact hi.symm

end UniqueCFT.Report.Arc.Output
end
