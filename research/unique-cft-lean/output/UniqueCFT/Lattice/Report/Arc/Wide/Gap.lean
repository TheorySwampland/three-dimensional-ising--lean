module

public import UniqueCFT.Lattice.Report.Arc.Wide.Drift
public import UniqueCFT.Lattice.Report.Arc.Wide.Swap
import Mathlib.Tactic.Ring

/-! The change in a remote observable is an exact conditional
covariance involving only the variation of the inner reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Instrument Radial
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

omit [Algebra ℝ A] in
private theorem covariance {U V d e c p r : A}
    (hp : p = d + c) (hV : p * V = e + c * U) (hr : p * r = 1) :
    U - V = (d * U - e) * r := by
  calc
    _ = (U-V)*(p*r) := by rw [hr,mul_one]
    _ = (p*U-p*V)*r := by ring
    _ = _ := by rw [hV,hp]; ring

theorem remote_gap (hc : Resampling.Compatible w a q) (ho : Odd n)
    (hm : m ≤ j) (x e : Site → Y) (f : (Site → Y) → A)
    (hf : ∀ y z, (∀ i, i ∉ box (Posterior.size n m) → y i = z i) → f y = f z) :
    expect w a q T j x e f - expect w a q T j (Function.update x 0 a) e f =
      (expect w a q T j x e (drift w a q T x e m) * expect w a q T j x e f -
        expect w a q T j x e (fun y => drift w a q T x e m y * f y)) *
        expect w a q T j (Function.update x 0 a) e (Posterior.odds T 0 a (x 0)) := by
  let b := Posterior.odds T 0 (x 0) a
  let c := Posterior.expect w a q T m x e b
  have he (y) : Posterior.expect w a q T m x y b = drift w a q T x e m y + c :=
    (sub_add_cancel _ _).symm
  refine covariance (c := c) ?_ ?_ (factor_swap w a q T j x e)
  · rw [expect_tower w a q T hc ho hm]
    have hh : expect w a q T j x e (fun _ => c) = c := by
      rw [expect,←Finset.sum_mul,mass_total,one_mul]
    change expect w a q T j x e (fun y => Posterior.expect w a q T m x y b) = _
    simp only [he,expect_add,hh]
  rw [swap,expect_tower w a q T hc ho hm]
  have hh (y) : Posterior.expect w a q T m x y (fun z => b z * f z) =
      drift w a q T x e m y * f y + c * f y := by
    rw [Posterior.expect_mul_outer w a q T x y b f hf,he,add_mul]
  change expect w a q T j x e
    (fun y => Posterior.expect w a q T m x y (fun z => b z * f z)) = _
  simp only [hh,expect_add,expect_mul]

end UniqueCFT.Report.Arc.Wide
end
