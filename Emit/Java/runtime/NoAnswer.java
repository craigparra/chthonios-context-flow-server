package flows.demo.runtime;

import java.util.Arrays;
import java.util.Collections;
import java.util.List;

/** A provided interface has no answer for these arguments. The run rests at the node that asked. */
public final class NoAnswer extends RuntimeException {
    private static final long serialVersionUID = 1L;

    private final String interfaceName;
    private final transient List<Object> arguments;

    public NoAnswer(String interfaceName, Object... arguments) {
        super(interfaceName + " has no answer for " + Arrays.toString(arguments));
        this.interfaceName = interfaceName;
        this.arguments = Collections.unmodifiableList(Arrays.asList(arguments.clone()));
    }

    public String interfaceName() {
        return interfaceName;
    }

    public List<Object> arguments() {
        return arguments;
    }
}
