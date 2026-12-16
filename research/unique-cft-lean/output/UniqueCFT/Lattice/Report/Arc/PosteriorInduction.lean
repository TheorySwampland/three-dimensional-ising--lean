module

public import UniqueCFT.Lattice.Report.Arc.PosteriorVariation
public import UniqueCFT.Lattice.Report.Arc.PosteriorLayer
public import UniqueCFT.Lattice.Report.Arc.PosteriorBase
public import UniqueCFT.Lattice.Report.Arc.RowLimit

/-! Each nilpotent order costs one fixed enlargement of the support
threshold, independent of the requested polynomial accuracy. This
gives a common threshold for all rows of the algebra-valued kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

set_option maxHeartbeats 500000 in
theorem transfer_identity {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ A)
    (hc : Resampling.Compatible w a q) (ho : Odd n)
    (K : ℕ) (l : A →ₗ[ℝ] ℝ) :
    stepError (row w a q T l) =
      transfer K (row w a q T l) (row w a q T B.residue.toLinearMap) +
      ∑ i, transfer K (row w a q T (lower B l (b i))) (row w a q T (b.coord i)) := by
  funext j x e e' f
  have hj : j/K ≤ j := Nat.div_le_self _ _
  rw [stepError,diff,LinearMap.sub_apply,row_tower w a q T b hc ho (hj.trans (Nat.le_succ j)),
    row_tower w a q T b hc ho hj l x e' f,add_sub_add_comm,← Finset.sum_sub_distrib]
  simp only [Pi.add_apply,Finset.sum_apply,transfer,diff,LinearMap.sub_apply]

variable [FiniteDimensional ℝ A]

set_option maxHeartbeats 600000 in
theorem level_decay (hc : Resampling.Compatible w a q) (ho : Odd n)
    (hb : ∀ l, Estimate w a q T l)
    (hs : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k m : ℕ, 64*(m+1) ≤ k →
      ∀ (x e e' : Site → Y) (f : (Site → Y) → ℝ), Reads (box m) f →
      (∀ y, |f y| ≤ 1) → (1+(k:ℝ))^p *
        |row w a q T B.residue.toLinearMap k x e f -
          row w a q T B.residue.toLinearMap k x e' f| ≤ C)
    (d : ℕ) : ∃ M : ℕ, 0 < M ∧ ∀ l : A →ₗ[ℝ] ℝ,
      (∀ y ∈ B.ideal^d, l y = 0) → Decays M (row w a q T l) := by
  induction d with
  | zero =>
    refine ⟨1,Nat.one_pos,fun l hl p => ⟨0,le_rfl,?_⟩⟩
    have h₀ (y : A) : l y = 0 := hl y (by rw [pow_zero,Ideal.one_eq_top]; trivial)
    intro j m _ x e e' f _ _
    simp only [row_expect,h₀,sub_zero,abs_zero,mul_zero,le_refl]
  | succ d ih =>
    obtain ⟨M,hM,hi⟩ := ih
    let b := Module.finBasis ℝ A
    refine ⟨width n M*64,Nat.mul_pos (width_pos n hM) (by decide),fun l hl => ?_⟩
    change negligible _ (stepError (row w a q T l))
    rw [transfer_identity w a q T b hc ho]
    refine negligible.add (negligible.leading a (width_pos n hM) (hb l).growth ?_ hs)
      (negligible.sum _ fun i => ?_)
    · intro j x e e' c
      rw [diff,LinearMap.sub_apply,row_const,row_const,sub_self]
    exact negligible.inner a hM (hi _ (lower_order hl (b i)))
      (hb _).growth (hb _).growth ((hb _).modulus (by obtain ⟨k,hk⟩ := ho; omega))

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}

theorem solved_of_estimate (hu : Resampling.realPart B q ∈ D.inputs)
    (ht : T.Matches D q) (hc : Resampling.Compatible w a q) (ho : Odd n)
    (hb : ∀ l, Estimate w a q T l) : Solved w a q T := by
  obtain ⟨M,hM,h⟩ := level_decay w a q T hc ho hb (base_screen D hu ht ho) B.order
  refine ⟨M,hM,fun l => Regular.exists_limit a ⟨hM,row_local _ _ _ _ _,(hb l).growth,h l ?_⟩⟩
  intro y hy
  rw [Null.Base.ideal,B.nil,Ideal.mem_bot] at hy
  rw [hy,map_zero]

end UniqueCFT.Report.Arc.Posterior
end

