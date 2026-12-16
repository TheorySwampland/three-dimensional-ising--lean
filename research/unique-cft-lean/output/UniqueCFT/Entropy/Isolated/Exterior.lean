module

public import UniqueCFT.Entropy.Planar.Diagonal.Approx
public import UniqueCFT.Entropy.WordPurifies

/-! Exterior information decreases to its value on the common
commutant. Purification reduces this to convergence from within on
the relative commutants of a fixed matrix factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {F X : VonNeumannAlgebra H} {S : ℕ → VonNeumannAlgebra H}

theorem inner_increasing (hm : Monotone S) (hS : ∀ n, S n ≤ X)
    (hg : ∀ B, (∀ n, S n ≤ B) → X ≤ B) (Ω : H) : Inner Ω S X :=
  limitHull.inner (hg _ fun n => limitHull.eventual
    ((eventually_ge_atTop n).mono fun _ hn => hm hn)) hS Ω

theorem relative_inner (hf : Factor F) (hm : Monotone S) (hS : ∀ n, S n ≤ X)
    (hg : ∀ B, (∀ n, S n ≤ B) → X ≤ B) (hi : F ≤ S 0) (Ω : H) :
    Inner Ω (fun n => meet (S n) F.commutant) (meet X F.commutant) := by
  have le {A B : VonNeumannAlgebra H} (h : A ≤ B) :
      meet A F.commutant ≤ meet B F.commutant :=
    le_meet.mpr ⟨(le_meet.mp le_rfl).1.trans h,(le_meet.mp le_rfl).2⟩
  apply inner_increasing (fun _ _ h => le (hm h)) (fun i => le (hS i))
  intro B hb
  let C := meet B F.commutant
  have hc : Apart C F := (le_meet.mp le_rfl).2
  have hu : X ≤ join C F := by
    apply hg
    intro n
    have hs : meet (S n) F.commutant ≤ C := le_meet.mpr ⟨hb n,(le_meet.mp le_rfl).2⟩
    exact (hf.join_relative (hi.trans (hm (Nat.zero_le n)))).symm.le.trans (join_mono hs le_rfl)
  have he : meet (join C F) F.commutant = C := hf.closedOver hc
  exact (le hu).trans (he.le.trans (le_meet.mp le_rfl).1)

theorem exterior_tendsto (hΩ : ‖Ω‖ = 1) (hf : Factor F) (hm : Monotone S)
    (hS : ∀ n, S n ≤ X) (hg : ∀ B, (∀ n, S n ≤ B) → X ≤ B) (hi : F ≤ S 0) :
    Tendsto (fun n => mutualInfo Ω F (S n).commutant) atTop
      (𝓝 (mutualInfo Ω F X.commutant)) := by
  have he {A : VonNeumannAlgebra H} (ha : F ≤ A) :
      mutualInfo Ω F A.commutant = 2 * factorEntropy Ω F -
        mutualInfo Ω F (meet A F.commutant) := by
    have hp := hf.purification hΩ (show Apart A.commutant F from anti ha)
    rw [cap,commutant_join,VonNeumannAlgebra.commutant_commutant] at hp
    exact eq_sub_of_add_eq hp
  have hd : Apart (meet X F.commutant) F := (le_meet.mp le_rfl).2
  have ht := (relative_inner hf hm hS hg hi Ω).mutual_tendsto hΩ hf hd.symm
  rw [he (hi.trans (hS 0))]
  exact (tendsto_const_nhds.sub ht).congr fun n => (he (hi.trans (hm (Nat.zero_le n)))).symm

end UniqueCFT.Entropy.Isolated
end
