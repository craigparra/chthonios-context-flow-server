package flows.demo.runtime;

/**
 * What the caller supplied for a node isn't a value of the node's output, or breaks the node's ensures. The run
 * stops: nothing proved of the flow covers what would follow.
 */
public final class ContractBroken extends RuntimeException {
    private static final long serialVersionUID = 1L;

    private final String flow;
    private final String node;
    private final transient Object input;
    private final transient Object output;

    public ContractBroken(String flow, String node, Object input, Object output) {
        super(flow + ", node " + node + ": the output " + output + " isn't what the node promises for " + input);
        this.flow = flow;
        this.node = node;
        this.input = input;
        this.output = output;
    }

    public String flow() {
        return flow;
    }

    public String node() {
        return node;
    }

    public Object input() {
        return input;
    }

    public Object output() {
        return output;
    }
}
