package flows.demo.runtime;

import java.util.function.Supplier;

/** What a node leaves a run with: a rest, or the node to go to next. */
public sealed interface Step {
    /** The run rests here. */
    record Rested(Rest rest) implements Step {}

    /** The run goes on: `next` runs the next node of the same flow on its input. */
    record Goto(Supplier<Step> next) implements Step {}

    static Step rest(Rest rest) {
        return new Rested(rest);
    }

    static Step go(Supplier<Step> next) {
        return new Goto(next);
    }

    /** Follows each step to the next, until the run rests. */
    static Rest run(Step first) {
        Step step = first;
        while (step instanceof Goto go) {
            step = go.next().get();
        }
        return ((Rested) step).rest();
    }
}
