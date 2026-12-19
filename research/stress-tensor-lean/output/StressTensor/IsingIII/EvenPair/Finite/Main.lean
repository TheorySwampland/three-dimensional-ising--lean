module

public import StressTensor.IsingIII.EvenPair.Finite.Geometry
public import StressTensor.IsingIII.EvenPair.Finite.Projection

/-! Fixation of two-point waves. The decomposition may contain arbitrary
single-point contributions at the threshold energy. Away from the finite
exceptional sets, exchanging the points removes both contributions. One
nonzero projected wave then fixes the common coefficient at every time. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Finite

open Filter UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {K : Type*} [AddCommGroup K] [Module ℝ K]
variable {X : Type*}
    (P : E →L[ℂ] E) (Y : X → X → ℝ → E) (S : X → K →ₗ[ℝ] (ℝ → E)) (w : ℝ → ℝ)

theorem fixed_of_good (hid : ∀ v, P (P v) = P v)
    (hs : ∀ x y, x ≠ y → ∀ t, 0 < t → Y x y t = Y y x t)
    (hn : ∀ x y, x ≠ y → ∃ t, 0 < t ∧ P (Y x y t) ≠ 0)
    (hd : ∀ x b, Decays w (S x b) (S x b) → ∀ t, 0 < t → S x b t = 0)
    {x y : X} (hxy : x ≠ y) (h₁ : y ∉ exceptions P Y S w x)
    (h₂ : x ∉ exceptions P Y S w y)
    {a : ℂ} {b c : K} (he : Decomposition P Y S x y a b c)
    (t : ℝ) (ht : 0 < t) : P (Y x y t) = Y x y t := by
  have hb : Decays w (S x b) (S x b) := by
    by_contra hg
    exact h₁ ⟨hxy,a,b,c,he,hg⟩
  have hc : Decays w (S y c) (S y c) := by
    by_contra hg
    refine h₂ ⟨hxy.symm,a,c,b,?_,hg⟩
    intro d hd'
    rw [hs y x hxy.symm d hd', he d hd', add_right_comm]
  have hscalar (d : ℝ) (hd' : 0 < d) : P (Y x y d) = a • Y x y d := by
    rw [he d hd', hd x b hb d hd', hd y c hc d hd', add_zero, add_zero]
  obtain ⟨d,hd',hnz⟩ := hn x y hxy
  have ha : a = 1 := by
    apply smul_left_injective ℂ hnz
    change a • P (Y x y d) = (1 : ℂ) • P (Y x y d)
    rw [one_smul, ← map_smul, ← hscalar d hd', hid]
  rw [hscalar t ht, ha, one_smul]

/-- Short-time orthogonality and continuity exclude every single-end
term in the projected pair, without a strict gap at the threshold. -/
theorem fixed [CompleteSpace E] [FiniteDimensional ℝ K] [TopologicalSpace X]
    [T1Space X] [∀ x : X, (𝓝[≠] x).NeBot]
    (hself : IsSelfAdjoint P) (hid : ∀ v, P (P v) = P v)
    (hc : ∀ t, 0 < t → ContinuousOn (fun p : X × X => Y p.1 p.2 t) {p | p.1 ≠ p.2})
    (hs : ∀ x y, x ≠ y → ∀ t, 0 < t → Y x y t = Y y x t)
    (hn : ∀ x y, x ≠ y → ∃ t, 0 < t ∧ P (Y x y t) ≠ 0)
    (hd : ∀ x b, Decays w (S x b) (S x b) → ∀ t, 0 < t → S x b t = 0)
    (hSS : ∀ x y, x ≠ y → ∀ b c, Decays w (S x b) (S y c))
    (hYS : ∀ x y, x ≠ y → ∀ z b, Decays w (Y x y) (S z b))
    (hYY : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Decays w (Y x y) (Y x z))
    (hdec : ∀ x y, x ≠ y → ∃ (a : ℂ) (b c : K), ∀ t, 0 < t →
      P (Y x y t) = a • Y x y t + S x b t + S y c t)
    (x y : X) (hxy : x ≠ y) (t : ℝ) (ht : 0 < t) : P (Y x y t) = Y x y t := by
  have hfin := exceptions_finite P Y S w hself hid hSS hYS hYY
  have hclosed : IsClosed {v : E | P v = v} := isClosed_eq P.continuous continuous_id
  refine extend_pairs hfin (hc t ht) hclosed ?_ x y hxy
  intro u v huv h₁ h₂
  obtain ⟨a,b,c,he⟩ := hdec u v huv
  exact fixed_of_good P Y S w hid hs hn hd huv h₁ h₂ (a := a) (b := b) (c := c) he t ht

#check @fixed_of_good
#print axioms fixed_of_good
#check @fixed
#print axioms fixed

end StressTensor.IsingIII.EvenPair.Finite
end
