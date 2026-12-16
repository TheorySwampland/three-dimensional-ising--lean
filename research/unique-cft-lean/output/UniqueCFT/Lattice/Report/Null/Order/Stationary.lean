module

public import UniqueCFT.Lattice.Report.Null.Order.Matrix

/-! Every finite-volume projection is the identity modulo
invisible readings. Consequently all the low-marker conditions
survive moving to an intermediate box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open QFTModel.Ising3D Resampling Radial
open scoped Classical TensorProduct

variable {A E : Type} [CommRing A] [AddCommGroup E] [Module A E]

theorem eventually_zero (F : Rapid A E) (m : ℕ) (u : ℕ → E)
    (h : ∀ j ≥ m, u j = 0) : u ∈ F.sequences := by
  induction m generalizing u with
  | zero =>
    rw [show u = 0 from funext fun j => h j (Nat.zero_le _)]
    exact F.sequences.zero_mem
  | succ m ih =>
    have he : delay E (u 0) (fun i => u (i+1)) = u := by
      funext i
      cases i <;> rfl
    rw [←he]
    exact F.delayed _ _ (ih _ (fun _ hj => h _ (Nat.succ_le_succ hj)))

theorem subtract_mem (F : Rapid A E) {P : ℕ → Module.End A E} (hp : Rapid.Nested P)
    (m : ℕ) (x : E) : x - P m x ∈ F.kernel P :=
  eventually_zero F m (fun j => P j (x - P m x)) fun j hj => by
    rw [map_sub,hp m j hj,sub_self]

variable {Y : Type} [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    {B : Base A} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}

theorem project_stationary {H : Type} [AddCommGroup H] [Module A H]
    (hc : Compatible w a q) (L : Bundle A Y →ₗ[A] H)
    (hz : ∀ x ∈ extended B w a q, L x = 0) (j : ℕ) (x : Bundle A Y) :
    L (project B w a q j x) = L x := by
  have hs := hz _ (subtract_mem ((localRapid Y).tensor A) (project_nested B w a q hc) j x)
  rw [map_sub,sub_eq_zero] at hs
  exact hs.symm

end UniqueCFT.Report.Null.Truncation
end
