package flows.demo.runtime;

import java.util.List;
import java.util.Optional;

/** How a run rested. Each says the flow and the node it rested at. */
public sealed interface Rest {
    String flow();

    String node();

    /** A node gave a case that ends the run. `value` is what the case carries, when it carries anything. */
    record Ended(String flow, String node, String caseName, Optional<Object> value) implements Rest {}

    /** The run reached a handoff node. */
    record HandedOff(String flow, String node, Object input) implements Rest {}

    /** No edge, or more than one, accepts the node's output. `matching` names the edges whose guards hold. */
    record NoEdge(String flow, String node, Object output, List<String> matching) implements Rest {}

    /** A gathering node answered Wait: some run it gathers hasn't finished. */
    record Waiting(String flow, String node) implements Rest {}

    /** An effect or relation node gave no answer. */
    record Unanswered(String flow, String node, Object input) implements Rest {}

    /** A provided interface had no answer for a call the node needed. */
    record UnansweredCall(String flow, String node, String interfaceName, List<Object> arguments) implements Rest {}
}
