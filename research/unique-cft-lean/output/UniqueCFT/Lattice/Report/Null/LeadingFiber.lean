module

public import UniqueCFT.Lattice.Report.Null.LeadingInvariant
public import UniqueCFT.Lattice.Report.Null.Parity
public import UniqueCFT.Lattice.Report.Null.Scalar

/-! The same deformed transfer may be tested against any other
real spectral level with the same transfer and invisible embedding. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {E H K N V A : Type}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup N] [Module ℝ N]
    [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]
    {B : Base A} {D : Mode ℝ E N H} {Z : Mode ℝ E N K}

def System.relabel (P : System B (D.scalar A)) (Z : Mode ℝ E N K)
    (hr : D.r = Z.r) (hi : D.incl = Z.incl) : System B (Z.scalar A) where
  R := P.R
  σ := P.σ
  near := by
    change B.Small 1 (P.R - Z.r.baseChange A)
    rw [← hr]
    exact P.near
  lift := by
    change B.Small 1 (P.σ - Z.incl.baseChange A)
    rw [← hi]
    exact P.lift
  invariant := P.invariant

theorem System.noLeading (P : System B (D.scalar A)) (Z : Mode ℝ E N K)
    (hr : D.r = Z.r) (hi : D.incl = Z.incl)
    {c : A} (hc : c = algebraMap ℝ A Z.value)
    {S I : Module.End ℝ E} {U J : Module.End ℝ K} {k : ℕ}
    (hsu : ∀ y, S (Z.U y) = Z.U (U y)) (hiu : ∀ y, I (Z.U y) = Z.U (J y))
    (hp : ∀ y, (1+(-1:ℝ)^k • J : Module.End ℝ K) ((1+U) y) = 0) :
    NoLeading B (LinearMap.range P.σ) P.R (S.baseChange A) (I.baseChange A) c k V :=
  noLeading_of_parity (P.relabel Z hr hi) rfl le_rfl hc
    (base_section A hsu) (base_section A hiu) (base_parity A hp)

end UniqueCFT.Report.Null
end
