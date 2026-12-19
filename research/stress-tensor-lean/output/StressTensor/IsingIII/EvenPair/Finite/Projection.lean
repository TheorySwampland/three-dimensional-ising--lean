module

public import StressTensor.IsingIII.EvenPair.Finite.Basic

/-! A projection identity tests two decompositions at a shared endpoint.
All terms except the two contributions from that endpoint vanish in
the normalized inner product. This bounds the number of exceptions by
the dimension of the parameter space, without choosing a preferred
decomposition at any pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Finite

open Filter UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {K : Type*} [AddCommGroup K] [Module ℝ K]
variable {X : Type*}
    (P : E →L[ℂ] E) (Y : X → X → ℝ → E) (S : X → K →ₗ[ℝ] (ℝ → E)) (w : ℝ → ℝ)

def Decomposition (x y : X) (a : ℂ) (b c : K) : Prop :=
  ∀ t, 0 < t → P (Y x y t) = a • Y x y t + S x b t + S y c t

/-- All second endpoints admitting a first-end contribution with
nonvanishing normalized diagonal term. -/
def exceptions (x : X) : Set X :=
  {y | x ≠ y ∧ ∃ (a : ℂ) (b c : K), Decomposition P Y S x y a b c ∧
    ¬ Decays w (S x b) (S x b)}

variable [CompleteSpace E]

theorem same_center (hself : IsSelfAdjoint P) (hid : ∀ v, P (P v) = P v)
    (hSS : ∀ x y, x ≠ y → ∀ b c, Decays w (S x b) (S y c))
    (hYS : ∀ x y, x ≠ y → ∀ z b, Decays w (Y x y) (S z b))
    (hYY : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Decays w (Y x y) (Y x z))
    {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a a' : ℂ} {b c b' c' : K}
    (h : Decomposition P Y S x y a b c) (h' : Decomposition P Y S x z a' b' c') :
    Decays w (S x b) (S x b') := by
  let f := a • Y x y + S x b + S y c
  let g := a' • Y x z + S x b' + S z c'
  have hy : Decays w (Y x y) g :=
    (((hYY x y z hxy hxz hyz).smul_right a').add_right (hYS x y hxy x b')).add_right
      (hYS x y hxy z c')
  have hfg : Decays w f g := by
    refine Tendsto.congr' ?_ hy
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hf : P (Y x y t) = f t := h t ht
    have hg : P (Y x z t) = g t := h' t ht
    have hw (u : E) : w t • P u = P (w t • u) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself
    change ⟪w t • Y x y t, w t • g t⟫_ℂ = ⟪w t • f t, w t • g t⟫_ℂ
    rw [← hf, ← hg, hw, hw, hsym.apply_clm, hid]
  have hc : Decays w (S y c) g :=
    (((hYS x z hxz y c).symm.smul_right a').add_right (hSS y x hxy.symm c b')).add_right
      (hSS y z hyz c c')
  have hb : Decays w (S x b) g := by
    apply (hy.smul_left a).cancel_left
    apply hc.cancel_left
    rw [add_comm]
    exact hfg
  apply ((hYS x z hxz x b).symm.smul_right a').cancel_right
  apply (hSS x z hxz b c').cancel_right
  rw [add_comm]
  exact hb

theorem exceptions_finite [FiniteDimensional ℝ K] (hself : IsSelfAdjoint P) (hid : ∀ v, P (P v) = P v)
    (hSS : ∀ x y, x ≠ y → ∀ b c, Decays w (S x b) (S y c))
    (hYS : ∀ x y, x ≠ y → ∀ z b, Decays w (Y x y) (S z b))
    (hYY : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Decays w (Y x y) (Y x z))
    (x : X) : (exceptions P Y S w x).Finite ∧
      (exceptions P Y S w x).ncard ≤ Module.finrank ℝ K := by
  classical
  have hh (y : exceptions P Y S w x) :
      ∃ (a : ℂ) (b c : K), Decomposition P Y S x y a b c ∧
        ¬ Decays w (S x b) (S x b) := y.property.2
  choose a b c hb using hh
  have hi : LinearIndependent ℝ b := by
    refine independent (fun y => (hb y).2) ?_
    intro y z hyz
    exact same_center P Y S w hself hid hSS hYS hYY y.property.1 z.property.1
      (fun he => hyz (Subtype.ext he)) (hb y).1 (hb z).1
  have hfin := Set.finite_coe_iff.mp hi.finite
  let := hfin.fintype
  exact ⟨hfin, (Set.fintypeCard_eq_ncard _).symm.le.trans hi.fintype_card_le_finrank⟩

#check @Decomposition
#print axioms Decomposition
#check @exceptions
#print axioms exceptions
#check @same_center
#print axioms same_center
#check @exceptions_finite
#print axioms exceptions_finite

end StressTensor.IsingIII.EvenPair.Finite
end
