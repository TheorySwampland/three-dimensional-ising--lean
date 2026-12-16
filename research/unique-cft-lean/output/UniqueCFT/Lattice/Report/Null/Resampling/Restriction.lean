module

public import UniqueCFT.Lattice.Report.Null.Resampling.Compatibility

/-! Compatibility follows from the actual physical table laws.
A Brook path in the small box is also a path of identical one-site
updates in the large box, with the same conditional ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open scoped Classical TensorProduct

variable {Y : Type} [Fintype Y] {i j : ℕ}

private theorem relative_path (Q : Site → (Site → Y) → Law Y) (hij : i ≤ j)
    (x : Site → Y) (z : Word Y j) (f : Law (Word Y j))
    (hf : Brook.Compatible f (entry Q (box j) x)) (u v : Word Y i) (L : List ↥(box i)) :
    Brook.ratio (entry Q (box i) (overwrite (box j) x z)) u v L =
      f.mass (renew z (Brook.walk u v L)) / f.mass (renew z v) := by
  induction L generalizing v with
  | nil => rw [Brook.ratio,Brook.walk,div_self (f.positive _).ne']
  | cons b L ih =>
    have ht := hf (embed hij b) (renew z v) (u b)
    have hh : renew z v (embed hij b) = v b := congrFun (part_renew hij z v) b
    rw [←renew_update hij,hh,entry,entry,overwrite_renew hij] at ht
    rw [Brook.ratio,Brook.walk,ih]
    refine Eq.trans ?_ (div_mul_div_cancel₀' (f.positive (renew z (Function.update v b (u b)))).ne'
      (f.mass (renew z v)) (f.mass (renew z (Brook.walk u (Function.update v b (u b)) L))))
    rw [ht]
    rfl

variable {ν : CriticalState} {p₀ : NormalizationTest} {P : Protocol ν p₀} {s : ℕ}
  (W : Allowed P s) (w : Weight) (a : P.menu.A)

theorem physical_difference (hij : i ≤ j) (x : Site → P.menu.A)
    (z : Word P.menu.A j) (u : Word P.menu.A i) :
    score w x (renew z u) (fun _ => a) (W.radial w a) -
      score w x z (fun _ => a) (W.radial w a) =
    score w (overwrite (box j) x z) u (fun _ => a) (W.radial w a) -
      score w (overwrite (box j) x z) (part hij z) (fun _ => a) (W.radial w a) := by
  let y := overwrite (box j) x z
  let f := region W.conditional (box j) x (fun _ => a)
  let g := region W.conditional (box i) y (fun _ => a)
  have hf : Brook.Compatible f (entry W.conditional (box j) x) :=
    W.limit.compatible x (fun _ => a)
  have hg : Brook.Compatible g (entry W.conditional (box i) (overwrite (box j) x z)) :=
    W.limit.compatible y (fun _ => a)
  have ht := relative_path W.conditional hij x z f hf u (part hij z) Finset.univ.toList
  have he : Brook.walk u (part hij z) Finset.univ.toList = u :=
    funext fun b => by simp [Brook.walk_mem]
  rw [he,renew_part] at ht
  apply Real.exp_injective
  rw [Real.exp_sub,Real.exp_sub]
  simp only [W.score_radial,hf.weight_eq,hg.weight_eq,
    div_div_div_cancel_right₀ (f.positive (fun _ => a)).ne',
    div_div_div_cancel_right₀ (g.positive (fun _ => a)).ne']
  exact ht.symm.trans (hg.weight_eq (part hij z) u)

end UniqueCFT.Report.Null.Resampling
end
