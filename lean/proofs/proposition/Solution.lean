-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Mathlib
import Target
import D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation

open private merge representatives edgeList rep allReps properReps subsetExponent
  quotientEdges bivariate cycleLabels
  from D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation

private theorem merge_eq : @GerlingConverseTarget.merge = @merge := rfl

private theorem edgeList_eq : @GerlingConverseTarget.edgeList = @edgeList := rfl

private theorem quotientEdges_eq : @GerlingConverseTarget.quotientEdges = @quotientEdges := rfl

private theorem cycleLabels_eq : @GerlingConverseTarget.cycleLabels = @cycleLabels := rfl

private theorem representatives_eq :
    @GerlingConverseTarget.representatives = @representatives := by
  funext V _ l
  induction l with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [GerlingConverseTarget.representatives, representatives, ih, merge_eq]

private theorem rep_eq : @GerlingConverseTarget.rep = @rep := by
  funext n S
  unfold GerlingConverseTarget.rep rep
  rw [representatives_eq, edgeList_eq]

private theorem allReps_eq : @GerlingConverseTarget.allReps = @allReps := by
  funext n S
  unfold GerlingConverseTarget.allReps allReps
  rw [rep_eq]

private theorem properReps_eq : @GerlingConverseTarget.properReps = @properReps := by
  funext n S
  unfold GerlingConverseTarget.properReps properReps
  rw [rep_eq]

private theorem subsetExponent_eq :
    @GerlingConverseTarget.subsetExponent = @subsetExponent := by
  funext n S
  unfold GerlingConverseTarget.subsetExponent subsetExponent
  rw [allReps_eq, properReps_eq]

private theorem bivariate_eq : @GerlingConverseTarget.bivariate = @bivariate := by
  funext n E
  unfold GerlingConverseTarget.bivariate bivariate
  rw [subsetExponent_eq]

private theorem cyclePolynomial_eq :
    @GerlingConverseTarget.cyclePolynomial =
      @D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation.cyclePolynomial := by
  funext n E g
  unfold GerlingConverseTarget.cyclePolynomial
    D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation.cyclePolynomial
  rw [bivariate_eq, quotientEdges_eq, cycleLabels_eq]
  rfl

/-- The frozen action with the same edges, action and adjacency proof. -/
private def toTarget {G : Type} [Group G] {n : ℕ}
    (A : D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation.GraphAction
      G n) : GerlingConverseTarget.GraphAction G n :=
  ⟨A.edges, A.ordered, A.action, A.preserves⟩

private theorem multiorbital_toTarget {G : Type} [Group G] [Fintype G] {n : ℕ}
    (A : D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation.GraphAction
      G n) :
    GerlingConverseTarget.multiorbital (toTarget A) =
      D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation.multiorbital A := by
  unfold GerlingConverseTarget.multiorbital
    D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation.multiorbital
  rw [cyclePolynomial_eq]
  rfl

private theorem orbital_toTarget {G : Type} [Group G] [Fintype G] {n : ℕ}
    (A : D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation.GraphAction
      G n) :
    GerlingConverseTarget.orbital (toTarget A) =
      D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation.orbital A := by
  unfold GerlingConverseTarget.orbital
    D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation.orbital
  rw [cyclePolynomial_eq]
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation.result
  intro G _ _ n m A B hA hB hF
  have hF' : GerlingConverseTarget.multiorbital (toTarget A) =
      GerlingConverseTarget.multiorbital (toTarget B) := by
    rw [multiorbital_toTarget, multiorbital_toTarget]
    exact hF
  have hO := h G n m (toTarget A) (toTarget B) hA hB hF'
  rw [orbital_toTarget, orbital_toTarget] at hO
  exact hO
