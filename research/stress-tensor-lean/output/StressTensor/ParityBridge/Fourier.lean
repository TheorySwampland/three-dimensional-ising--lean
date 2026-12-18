module

public import StressTensor.ParityBridge.Fold

/-! Every word of even color counts can be matched into same-color pairs.
No permutation of orbit representatives changes the matrix element. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open QFTInfra.Foundation StressTensor.Cone StressTensor.Separation

private theorem zero_of_counts {E : MatrixElement} (he : Separation.Symmetric E) (l : List Letter)
    (hc : ∀ i, Even ((l.map Prod.fst).count i))
    (hs : ∀ p, (l.map Prod.snd).Perm (centers p) → matrix E p = 0) :
    fold E l = 0 := by
  classical
  induction l using WellFounded.induction (measure (List.length (α := Letter))).wf generalizing E with
  | h l ih =>
    cases l with
    | nil => exact hs [] (.refl [])
    | cons e l =>
      obtain ⟨c,x⟩ := e
      have hm : c ∈ l.map Prod.fst := by
        have h := Nat.even_iff.mp (hc c)
        simp only [List.map_cons, List.count_cons_self] at h
        apply List.count_pos_iff.mp
        omega
      obtain ⟨⟨d,y⟩,hy,hc'⟩ := List.mem_map.mp hm
      change d = c at hc'
      subst d
      let w := l.erase (c,y)
      have hp : ((c,x) :: l).Perm ((c,x) :: (c,y) :: w) :=
        (List.perm_cons_erase hy).cons _
      have hm' (i : Fin 4) : Even ((w.map Prod.fst).count i) := by
        have h := Nat.even_iff.mp (hc i)
        rw [(hp.map Prod.fst).count_eq] at h
        simp only [List.map_cons, List.count_cons] at h
        rw [Nat.even_iff]
        omega
      rw [fold_perm he hp, fold_pair]
      apply Finset.sum_eq_zero
      intro a _
      have hlen := hp.length_eq
      simp only [List.length_cons] at hlen
      have hw : w.length < ((c,x) :: l).length := by rw [List.length_cons]; omega
      refine mul_eq_zero_of_right _ (ih w hw (he.insert a x y) hm' ?_)
      intro p ht
      exact hs ((a,x,y) :: p) ((hp.map Prod.snd).trans ((ht.cons y).cons x))

theorem fourier_zero {E : MatrixElement} (he : Separation.Symmetric E) (hs : separated E)
    {n : ℕ} {c : Fin n → Fin 4} (hc : Paired c) {x : Config 2 n}
    (hch : ∀ i, Chamber (x i)) (ha : Pairwise fun i j => Apart (x i) (x j)) :
    (∑ g : Fin n → Fin 4, (∏ i, weight (c i) (g i)) *
      E (List.ofFn (fun i => act (g i) (x i)))) = 0 := by
  rw [← fold_ofFn]
  apply zero_of_counts he
  · rw [List.map_ofFn]
    exact hc
  intro p hp
  rw [List.map_ofFn] at hp
  change (List.ofFn x).Perm (centers p) at hp
  apply hs
  constructor
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mpr hz)
    exact hch i
  · refine (hp.pairwise_iff (fun h g a => (h a g).symm)).mp ?_
    exact List.pairwise_ofFn.mpr fun _ _ hij => ha hij.ne

theorem fourier_append_zero {E : MatrixElement} (he : Separation.Symmetric E) (hs : separated E)
    {n m : ℕ} {c : Fin n → Fin 4} {d : Fin m → Fin 4} (hc : parity c = parity d)
    {x : Config 2 (n+m)} (hch : ∀ i, Chamber (x i))
    (ha : Pairwise fun i j => Apart (x i) (x j)) :
    (∑ g : Fin (n+m) → Fin 4, (∏ i, weight (Fin.append c d i) (g i)) *
      E (List.ofFn (fun i => act (g i) (x i)))) = 0 :=
  fourier_zero he hs (paired_append hc) hch ha

end StressTensor.ParityBridge
end
