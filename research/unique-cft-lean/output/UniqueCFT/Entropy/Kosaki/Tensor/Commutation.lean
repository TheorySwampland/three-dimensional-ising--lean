module

public import UniqueCFT.Entropy.Kosaki.Tensor.Corner

/-! The real spatial tensor commutation theorem for two full symmetric
corners. No separability, cyclic vector or finite matrix basis is
required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set
open scoped RealInnerProductSpace Topology TensorProduct

namespace TensorModel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (M : TensorModel E F) {A B : StarSubalgebra ℝ (E →L[ℝ] E)}
    {T : F →L[ℝ] F}

/-- An operator respecting both one-sided commutants belongs to the
bicommutant of elementary products. -/
theorem centralizer (P : FullCorner A) (Q : FullCorner B)
    (hx : ∀ a ∈ (A : Set (E →L[ℝ] E)).centralizer, M.act a 1 * T = T * M.act a 1)
    (hy : ∀ b ∈ (B : Set (E →L[ℝ] E)).centralizer, M.act 1 b * T = T * M.act 1 b) :
    T ∈ (Set.image2 M.act (A : Set (E →L[ℝ] E))
      (B : Set (E →L[ℝ] E))).centralizer.centralizer := by
  intro Y hY
  have he (p : E →L[ℝ] E) (hp : p ∈ A) (q : E →L[ℝ] E) (hq : q ∈ B) :
      M.act p q * Y = Y * M.act p q := hY _ ⟨p,hp,q,hq,rfl⟩
  apply M.left_full P Q
  intro a ha b hb
  apply M.right_full P Q
  intro c hc d hd
  have hs := M.corner_commute P Q hx hy ha hb hc hd (Y := 1)
    (fun _ _ _ _ => by rw [mul_one,one_mul])
  rw [mul_one,one_mul] at hs
  have hz := M.corner_commute P Q hx hy ha hb hc hd he
  rw [hs] at hz
  let L := M.act (P.proj*a) (Q.proj*b)
  let R := M.act (c*P.proj) (d*Q.proj)
  have hL : L * Y = Y * L := he _ (mul_mem P.mem ha) _ (mul_mem Q.mem hb)
  have hR : R * Y = Y * R := he _ (mul_mem hc P.mem) _ (mul_mem hd Q.mem)
  change L * (Y * T) * R = L * (T * Y) * R
  calc
    _ = Y * (L * (T * R)) := by rw [← mul_assoc L Y, hL]; simp only [mul_assoc]
    _ = L * (T * R) * Y := hz.symm
    _ = _ := by simp only [mul_assoc,hR]

end TensorModel
end UniqueCFT.Entropy.Kosaki
end

