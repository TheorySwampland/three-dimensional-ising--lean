module

public import UniqueCFT.Entropy.Planar.Diagonal.Approx

/-! Local finite-dimensional approximation. All finitely many operators
share one matrix factor, but there is no norm bound or consistency
requirement between different finite problems. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℕ → VonNeumannAlgebra H} {X : VonNeumannAlgebra H}

/-- Finite strong-star tests satisfied in one internal matrix factor. -/
def FiniteTest (Y : VonNeumannAlgebra H) (F : Finset (H →L[ℂ] H)) (V : Finset H) (ε : ℝ) : Prop :=
  ∃ A : VonNeumannAlgebra H, Factor A ∧ A ≤ Y ∧
    ∀ a ∈ F, ∃ b ∈ A, ∀ v ∈ V, Near a b v ε

def FiniteApprox (X : VonNeumannAlgebra H) : Prop :=
  ∀ F : Finset (H →L[ℂ] H), (∀ a ∈ F, a ∈ X) →
    ∀ V : Finset H, ∀ ε : ℝ, 0 < ε → FiniteTest X F V ε

def EventualFinite (S : ℕ → VonNeumannAlgebra H) (X : VonNeumannAlgebra H) : Prop :=
  ∀ F : Finset (H →L[ℂ] H), (∀ a ∈ F, a ∈ X) →
    ∀ V : Finset H, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, FiniteTest (S n) F V ε

theorem Approximable.finiteApprox (h : Approximable X) : FiniteApprox X := by
  obtain ⟨U,hU⟩ := h
  intro F hF V ε hε
  have he : ∀ᶠ n in atTop, ∀ a ∈ F, ∃ b ∈ U n, ∀ v ∈ V, Near a b v ε :=
    (eventually_all_finset F).mpr fun a ha => Approx.near (hU.recover a (hF a ha)) V hε
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨_,hU.factor n,hU.subset n,hn⟩

theorem FiniteApprox.factor (h : FiniteApprox X) : ∃ A : VonNeumannAlgebra H, Factor A ∧ A ≤ X := by
  obtain ⟨A,ha,hx,_⟩ := h ∅ (by simp) ∅ 1 one_pos
  exact ⟨A,ha,hx⟩

theorem FiniteApprox.eventual (h : FiniteApprox X) : EventualFinite (fun _ => X) X :=
  fun F hF V ε hε => Eventually.of_forall fun _ => h F hF V ε hε

/-- Transfer the finite problem to one late subalgebra and then solve
it there. Both choices are simultaneous for the finite operator list. -/
theorem eventualFinite_of_limitHull (ha : ∀ n, FiniteApprox (S n)) (hx : X ≤ limitHull S) :
    EventualFinite S X := by
  classical
  intro F hF V ε hε
  have he : ∀ᶠ n in atTop, ∀ a ∈ F, ∃ b ∈ S n, ∀ v ∈ V, Near a b v (ε/2) :=
    (eventually_all_finset F).mpr fun a ha =>
      eventually_near (mem_limitHull.mp (hx (hF a ha))) V (half_pos hε)
  filter_upwards [he] with n hn
  choose! b hb hv using hn
  have hb' : ∀ b' ∈ F.image b, b' ∈ S n := by
    intro b' hb'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb'
    exact hb a ha
  obtain ⟨A,hA,hs,ht⟩ := ha n _ hb' V _ (half_pos hε)
  refine ⟨A,hA,hs,?_⟩
  intro a ha
  obtain ⟨c,hc,hc'⟩ := ht _ (Finset.mem_image_of_mem b ha)
  refine ⟨c,hc,fun v hv' => ?_⟩
  simpa only [add_halves] using (hv a ha v hv').trans (hc' v hv')

end UniqueCFT.Entropy.PulseWord.Algebra
end
