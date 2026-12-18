module

public import StressTensor.Cone.Test
import StressTensor.Detect.Fold

/-! Over disjoint chamber probes, each point has four distinct mirror
images and all images from different probes are separated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Separation

variable {x y : Point 2} {n : ℕ} {f : Fin n → RealTest}

theorem chamber_identity {g : Fin 4} (hx : Chamber x) (hy : Chamber (act g x)) : g = 0 := by
  fin_cases g
  · rfl
  · exact False.elim ((neg_neg_of_pos hx.1).not_ge
      (show (0:ℝ) ≤ -x 0 by simpa [act] using hy.1.le))
  · exact False.elim ((neg_neg_of_pos hx.2).not_ge
      (show (0:ℝ) ≤ -x 1 by simpa [act] using hy.2.le))
  · exact False.elim ((neg_neg_of_pos hx.1).not_ge
      (show (0:ℝ) ≤ -x 0 by simpa [act] using hy.1.le))

theorem chamber_unique {g h : Fin 4} (hx : Chamber x) (hy : Chamber y)
    (e : act g x = act h y) : x = y ∧ g = h := by
  have he : act (op h g) x = y := by rw [act_op, e, act_twice]
  have hg := chamber_identity (g := op h g) hx (he.symm ▸ hy)
  rw [hg, act_zero] at he
  exact ⟨he, (op_cancel h g).symm.trans (by rw [hg, zero_op]) |>.symm⟩

theorem apart_of_probe (hf : ∀ i, Probe (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    {p : Config 2 n} (hp : ∀ i, p i ∈ tsupport ⇑(f i)) :
    Pairwise fun i j => Apart (p i) (p j) := by
  intro i j hij g h e
  have he := (chamber_unique ((hf i).chamber _ (hp i)) ((hf j).chamber _ (hp j)) e).1
  exact Set.disjoint_left.mp (hd i j hij) (hp i) (he.symm ▸ hp j)

theorem orbit_injective (hf : ∀ i, Probe (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    {p : Config 2 n} (hp : ∀ i, p i ∈ tsupport ⇑(f i)) :
    Function.Injective (fun u : Fin n × Fin 4 => act u.2 (p u.1)) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ e
  have hij : i = j := by
    by_contra hn
    exact apart_of_probe hf hd hp hn g h e
  exact Prod.ext hij (chamber_unique ((hf i).chamber _ (hp i)) ((hf j).chamber _ (hp j)) e).2

theorem image_disjoint (hf : ∀ i, Probe (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    Pairwise fun u v : Fin n × Fin 4 =>
      Disjoint (tsupport ⇑(image u.2 (f u.1))) (tsupport ⇑(image v.2 (f v.1))) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ hne
  apply Set.disjoint_left.mpr
  intro w hw hw'
  have hi : act g w ∈ tsupport ⇑(f i) := image_tsupport _ _ hw
  have hj : act h w ∈ tsupport ⇑(f j) := image_tsupport _ _ hw'
  obtain ⟨e, he⟩ := chamber_unique (g := g) (h := h)
    ((hf i).chamber _ hi) ((hf j).chamber _ hj) (by rw [act_twice, act_twice])
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hd i j hn) hi (e.symm ▸ hj)
  exact hne (Prod.ext hij he)

end StressTensor.Cone
end
