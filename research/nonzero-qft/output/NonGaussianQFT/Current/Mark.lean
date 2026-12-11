module

public import NonGaussianQFT.Current.MarkBasic
public import NonGaussianQFT.Current.PairingVisit

/-!
# Disclosing the components hit by a finite set of marks

On prescribing the reached set, no occupied edge crosses into the
complement. The two currents there are independent with their exterior
sources. All identities use unnormalized finite sums and allow zero
source-sector mass.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)
variable {D S T W : Finset V} {p p' q q' : Source V}

/-- Factor an observable which is a product of functions of the two
restrictions of one current. -/
theorem sum_mass_split_mul (hd : Disjoint S T) (hp : SupportedIn p S) (hp' : SupportedIn p' T)
    (A B : State E → ℝ) :
    (∑ n, g.mass (S ∪ T) (p + p') n * (if occupied n ⊆ g.edges S ∪ g.edges T then
        A (cut (g.edges S) n) * B (cut (g.edges T) n) else 0)) =
      (∑ a, g.mass S p a * A a) * (∑ b, g.mass T p' b * B b) := by
  rw [g.sum_mass_split hd hp hp' (fun a b => A a * B b), Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Factor the two-current law across a cut with no occupied crossing.
Each observable can depend on both colors on its side of the cut. -/
theorem two_split_mul (hd : Disjoint S T)
    (hp : SupportedIn p S) (hp' : SupportedIn p' T)
    (hq : SupportedIn q S) (hq' : SupportedIn q' T) (A B : State E → State E → ℝ) :
    g.two (S ∪ T) (p + p') (q + q') (fun n m =>
      if occupied n ⊆ g.edges S ∪ g.edges T ∧ occupied m ⊆ g.edges S ∪ g.edges T then
        A (cut (g.edges S) n) (cut (g.edges S) m) *
          B (cut (g.edges T) n) (cut (g.edges T) m) else 0) =
      g.two S p q A * g.two T p' q' B := by
  let H (a : State E) := ∑ c, g.mass S q c * A a c
  let K (b : State E) := ∑ d, g.mass T q' d * B b d
  calc
    _ = ∑ n, g.mass (S ∪ T) (p + p') n * (if occupied n ⊆ g.edges S ∪ g.edges T then
        H (cut (g.edges S) n) * K (cut (g.edges T) n) else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      by_cases hn : occupied n ⊆ g.edges S ∪ g.edges T
      · simp only [hn, true_and, ite_true]
        rw [g.sum_mass_split_mul hd hq hq' (A (cut (g.edges S) n)) (B (cut (g.edges T) n))]
      · simp [hn]
    _ = _ := by
      rw [g.sum_mass_split_mul hd hp hp' H K]
      simp only [H, K, two, Finset.mul_sum, mul_assoc]

/-- Disclose the union of all components meeting the marks. Sources may
be prescribed on either side. The remaining observable sees the exterior
currents only. -/
theorem two_reached_factor_source (hw : W ⊆ S) (hs : S ⊆ D)
    (hp : SupportedIn p S) (hp' : SupportedIn p' (D \ S))
    (hq : SupportedIn q S) (hq' : SupportedIn q' (D \ S)) (F : State E → State E → ℝ) :
    g.two D (p + p') (q + q') (fun n m => if g.reached (occupied n ∪ occupied m) W = S then
      F (cut (g.edges (D \ S)) n) (cut (g.edges (D \ S)) m) else 0) =
    g.two S p q (fun n m => if g.reached (occupied n ∪ occupied m) W = S then 1 else 0) *
      g.two (D \ S) p' q' F := by
  have hsplit := g.two_split_mul Finset.disjoint_sdiff hp hp' hq hq'
    (fun n m => if g.reached (occupied n ∪ occupied m) W = S then 1 else 0) F
  rw [Finset.union_sdiff_of_subset hs] at hsplit
  refine Eq.trans ?_ hsplit
  unfold two
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : g.mass D (p + p') n = 0
  · simp [hn]
  by_cases hm : g.mass D (q + q') m = 0
  · simp [hm]
  have hu := Finset.union_subset (g.occupied_subset_of_mass_ne_zero hn)
    (g.occupied_subset_of_mass_ne_zero hm)
  simp only [g.reached_eq_iff_split hw hu, Finset.union_subset_iff,
    Finset.union_inter_distrib_right, occupied_cut, ite_and, ite_mul, one_mul, zero_mul]

/-- When all sources lie outside the disclosed components, their interior
factor is the same as for two vacuum currents. -/
theorem two_reached_factor (hw : W ⊆ S) (hs : S ⊆ D)
    (hp : SupportedIn p (D \ S)) (hq : SupportedIn q (D \ S)) (F : State E → State E → ℝ) :
    g.two D p q (fun n m => if g.reached (occupied n ∪ occupied m) W = S then
      F (cut (g.edges (D \ S)) n) (cut (g.edges (D \ S)) m) else 0) =
    g.markBlock S W * g.two (D \ S) p q F := by
  simpa only [zero_add, markBlock] using
    g.two_reached_factor_source hw hs (supportedIn_zero S) hp (supportedIn_zero S) hq F

/-- The mass of a prescribed reached set with both sources in its complement. -/
theorem two_reached_factor_const (hw : W ⊆ S) (hs : S ⊆ D)
    (hp : SupportedIn p (D \ S)) (hq : SupportedIn q (D \ S)) :
    g.two D p q (fun n m => if g.reached (occupied n ∪ occupied m) W = S then 1 else 0) =
    g.markBlock S W * g.Z (D \ S) p * g.Z (D \ S) q := by
  simpa only [two_const_one, mul_assoc] using g.two_reached_factor hw hs hp hq (fun _ _ => 1)

/-- Decompose an arbitrary two-current observable according to the
realized set of components that meet the marks. -/
theorem two_reached_sum (hw : W ⊆ D) (p q : Source V) (F : Finset V → State E → State E → ℝ) :
    g.two D p q (fun n m => F (g.reached (occupied n ∪ occupied m) W) n m) =
      ∑ S ∈ D.powerset with W ⊆ S, g.two D p q (fun n m =>
        if g.reached (occupied n ∪ occupied m) W = S then F S n m else 0) := by
  let C := D.powerset.filter fun S => W ⊆ S
  unfold two
  rw [Finset.sum_comm (s := C)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm (s := C)]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : g.mass D p n = 0
  · simp [hn]
  by_cases hm : g.mass D q m = 0
  · simp [hm]
  have hr : g.reached (occupied n ∪ occupied m) W ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, g.subset_reached _ W⟩
    exact g.reached_subset (Finset.union_subset (g.occupied_subset_of_mass_ne_zero hn)
      (g.occupied_subset_of_mass_ne_zero hm)) hw
  rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hr]

/-- The exterior of a vacuum disclosure is itself a vacuum pair on the
surviving graph. The observable may also use the realized deletion set. -/
theorem two_vacuum_reached (hw : W ⊆ D) (F : Finset V → State E → State E → ℝ) :
    g.two D 0 0 (fun n m =>
      let S := g.reached (occupied n ∪ occupied m) W
      F S (cut (g.edges (D \ S)) n) (cut (g.edges (D \ S)) m)) =
    ∑ S ∈ D.powerset with W ⊆ S, g.markBlock S W * g.two (D \ S) 0 0 (F S) := by
  rw [g.two_reached_sum hw 0 0 (fun S n m => F S (cut (g.edges (D \ S)) n)
    (cut (g.edges (D \ S)) m))]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hs, hwS⟩ := Finset.mem_filter.mp hS
  exact g.two_reached_factor hwS (Finset.mem_powerset.mp hs)
    (supportedIn_zero _) (supportedIn_zero _) (F S)

/-- The marked components and their vacuum exterior exhaust the full
two-current partition sum. -/
theorem sum_markBlock (D W : Finset V) (hw : W ⊆ D) :
    (∑ S ∈ D.powerset with W ⊆ S, g.markBlock S W * g.Z (D \ S) 0 ^ 2) = g.Z D 0 ^ 2 := by
  simpa only [two_const_one, sq] using (g.two_vacuum_reached hw (fun _ _ _ => 1)).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
