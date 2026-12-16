module

public import UniqueCFT.Lattice.Report.Arc.LowerCommutator
public import UniqueCFT.Lattice.Report.Null.Orthogonal

/-! Exchange of two compatible marked systems. The moving readout
and the two one-step identities are supplied by the chosen markers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial Posterior
open scoped Classical TensorProduct

variable {A B Y H E N K : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup N] [Module A N] [AddCommGroup K] [Module B K]

def LowerEq (D : Differential A B) (M : A ⊗[ℝ] H →ₗ[A] A ⊗[ℝ] E)
    (M' : B ⊗[ℝ] H →ₗ[B] B ⊗[ℝ] E) : Prop := D.lowerMap M = M'

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    {n : ℕ} {b : Base A} {c : Base B} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {r : B ⊗[ℝ] Space Y} {T : Reading b n Y} {S : Reading c n Y}
    {V : Local B Y} {ℓ : Local B Y →ₗ[B] B} {φ ψ : Y → Y}
    {I : Mode A (Local A Y) N (Mark A H)} {J : Mode B (Local B Y) K (Mark B H)}
    {P : System b I} {Q : System c J}

set_option maxHeartbeats 1000000 in
theorem marker_commutes (F : Marker P) (G : Marker Q) (D : Differential A B)
    (hn : 2 ≤ n) (h : Solved w a q T) (hr : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hw : WordLaw w a q q T) (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead G.L)
    (hρ : D.project.toLinearMap.rTensor _ q = r)
    (hτ : T.project c D.project = S)
    (hM : LowerEq D F.M G.M) (hC : LowerEq D F.C G.C)
    (hP : P.R = reverse w a q T) (hQ : Q.R = reverse w a r S)
    (hp : LinearMap.range P.σ = Resampling.extended b w a q)
    (hq : LinearMap.range Q.σ = Resampling.extended c w a r)
    (hs : SymmetricRows (reverse w a r S) ℓ φ ψ)
    (hv : ScalarDensity ℓ φ ψ V)
    (hi : ScalarDensity ℓ φ ψ (D.insertion c T (reverse w a r S) 0 (unit B Y)))
    (hW : RapidZero a (transported n (reverse w a r S) V
      (D.insertion c T (reverse w a r S) 0 (unit B Y)) - V))
    (hx : ∀ v, SpatialBound n G.L (G.M v) ℓ φ ψ) :
    Commutes D G.L F.M F.C V hn := by
  have ht := lower_commutator (H := H) (Y := Y) (q := q) (T := T)
    (r := r) (T' := S) (D := D) (M := F.M) (M' := G.M) (C := F.C) (C' := G.C)
    (L := G.L) (ℓ := ℓ) (φ := φ) (ψ := ψ) (V := V) hn h hr ho hw hV hL hρ hτ hM hC G.LM
    (by rw [← hP,← hp]; exact F.RM)
    (by rw [← hq]; exact fun _ hx => G.toReadout.kill_range hx)
    (by rw [← hQ]; exact G.LR) hs hv hi hW hx
  exact ht

end UniqueCFT.Report.Arc
end
